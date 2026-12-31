"""Development audit. Keep upstream replay's strict rejection criteria intact."""
import json
import re
import subprocess
from hashlib import sha256
from pathlib import Path
from replay import cmds, replay
from replay_checks import CHECKERS, TARGETS, check_logs, require

require(set(cmds) == CHECKERS, "checker set changed")
require(sha256(Path("names").read_bytes()).hexdigest() ==
        "53f024510113fd32f0d8a077025a59b64e44f3bd2a5e4e69d6555d873248a631", "changed proof roots")
names = Path("names").read_text().splitlines()
axioms = Path("audit.log").read_text().splitlines()
if len(axioms) != len(names):
    raise SystemExit("missing axiom report")
for name, line in zip(names, axioms, strict=True):
    if line == f"'{name}' does not depend on any axioms":
        continue
    match = re.fullmatch(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]+)\]", line)
    if not match or set(match[1].split(", ")) - {"Classical.choice", "Quot.sound", "propext"}:
        raise SystemExit("unexpected dependency " + line)

data = Path("theorem.ndjson").read_bytes()
require(sha256(data).hexdigest() ==
        "c94dbb2de81deee5f42fc10870bbc6ac996dbd617e7a7de21b644089efdfecbf",
        "unexpected proof export for this pinned revision")
if b"sorryAx" in data or b"ofReduceBool" in data:
    raise SystemExit("untrusted reduction or proof")
lines = data.splitlines()
index = {0: ""}
seen = {}
for i, line in enumerate(lines):
    item = json.loads(line)
    if "in" in item and "str" in item:
        s = item["str"]
        index[item["in"]] = (index.get(s["pre"], "?") + "." + s["str"]).strip(".")
    if "thm" in item:
        seen[index.get(item["thm"]["name"])] = i
if set(names) - set(seen):
    raise SystemExit("missing " + str(set(names) - set(seen)))
print("Export contains", len(names), "requested theorems", flush=True)

logs = Path("logs")
logs.mkdir()
results = replay(logs)
print("Upstream replay (intact, clean rejection)", results, flush=True)
passed = len(results) == 6 and set(results) == set(cmds) and all(
    value == (True, True) for value in results.values()
)

# Also corrupt the new results themselves. Keep all unrelated records intact.
mutations = {}
for short in TARGETS:
    name = "BehaviorRank.Affine." + short
    i = seen[name]
    obj = json.loads(lines[i])
    require(obj["thm"]["value"] != obj["thm"]["type"], "ineffective mutation")
    obj["thm"]["value"] = obj["thm"]["type"]
    buf = lines.copy()
    buf[i] = json.dumps(obj, separators=(",", ":")).encode()
    bad = b"\n".join(buf) + b"\n"
    Path("targeted.ndjson").write_bytes(bad)
    mutations[name] = sha256(bad).hexdigest()
    statuses = {}
    for checker, cmd in cmds.items():
        arg = "targeted.ndjson"
        if checker == "nanoda":
            config = json.loads(Path("nano.json").read_text())
            config["export_file_path"] = arg
            arg = "targeted.json"
            Path(arg).write_text(json.dumps(config))
        try:
            p = subprocess.run([*cmd.split(), arg], stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=240)
            log = p.stdout.decode(errors="replace")
            code = p.returncode
        except subprocess.TimeoutExpired:
            log, code = "timeout", -1
        (logs / f"{checker}.{short}.log").write_text(f"{code}\n{log}")
        require(Path("targeted.ndjson").read_bytes() == bad, "mutation changed during replay")
        clean = code == 1 and "panic" not in log.lower() and bool(re.search(
            r"rejects the solution|type mismatch|type error|does not match|failed to check|mismatch|not defeq|not definitionally equal",
            log, re.I))
        statuses[checker] = "clean" if clean else ("panic" if "panic" in log.lower() else "failed")
        passed &= clean
    print(short, statuses, flush=True)
if not passed:
    raise SystemExit("Incomplete development replay. See individual logs.")
check_logs(logs)
require(len(set(mutations.values())) == 6, "missing distinct mutation")
Path("mutations.json").write_text(json.dumps(mutations, indent=2) + "\n")
print("Verified 6 intact acceptances and 42 clean rejections")
