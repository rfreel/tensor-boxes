"""Trusted operator entry point. Accepts data, never code, from the solver."""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path as P

from replay import cmds, replay

root = P(__file__).resolve().parent


def sha(data):
    return hashlib.sha256(data).hexdigest()


def need(v, label):
    if not v:
        raise ValueError(label)


def unique(pairs):
    d = dict(pairs)
    need(len(d) == len(pairs), "duplicate key")
    return d


def parse(data):
    return json.loads(data, object_pairs_hook=unique)


def read(p):
    need(
        p.is_file() and not p.is_symlink() and p.stat().st_size <= 1048576, "input file"
    )
    return p.read_bytes()


def freeze(anchor):
    raw = read(root / "contract.json")
    need(sha(raw) == anchor, "contract digest")
    spec = parse(raw)
    for name, h in spec["files"].items():
        need(sha(read(root / name)) == h, name)
    return spec


def evaluate(spec, raw):
    rows = [parse(s) for s in raw.splitlines()]
    tasks = spec["tasks"]
    need(len(rows) == len(tasks), "denominator")
    results = {}
    for r in rows:
        need(
            type(r) == dict and set(r) == {"id", "side", "certificate"}, "closed schema"
        )
        k = r["id"]
        need(type(k) == str and k in tasks and k not in results, "task key")
        ref = tasks[k]
        need(
            (r["side"], r["certificate"])
            in [("unknown", None), (ref["side"], ref["certificate"])],
            "wrong claim, polarity or proof",
        )
        results[k] = r["side"] != "unknown"
    families = sorted({v["family"] for v in tasks.values()})
    rates = []
    for f in families:
        group = [results[k] for k, v in tasks.items() if v["family"] == f]
        rates.append(Fraction(sum(group), len(group)))
    mean = sum(rates) / len(rates)
    return {
        "checked": sum(results.values()),
        "assigned": len(tasks),
        "per_family": dict(zip(families, map(str, rates))),
        "mean": str(mean),
        "floor": str(min(rates)),
        "development_score": str((mean + min(rates)) / 2),
    }


def axiom_gate(text, names, allowed):
    rows = text.strip().splitlines()
    need(len(rows) == len(names), "audit coverage")
    for row, name in zip(rows, names, strict=True):
        if row == f"'{name}' does not depend on any axioms":
            continue
        m = re.fullmatch(
            re.escape("'" + name + "'") + r" depends on axioms: \[([^\]]+)\]", row
        )
        need(m and set(m[1].split(", ")) <= set(allowed), "axiom violation")


def run(spec, report, folder):
    def call(name, args, ok=True):
        p = subprocess.run(
            args,
            check=False,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=240,
        )
        (folder / (name + ".log")).write_bytes(p.stdout)
        need((p.returncode == 0 if ok else p.returncode == 1), name)
        return p.stdout.decode()

    version = call("version", ["lean", "--version"])
    need(spec["lean_commit"] in version and "version 4.36.0," in version, "Lean pin")
    names = P("names").read_text().split()
    call("assemble", [sys.executable, "-I", "build.py"])
    call(
        "compile",
        ["lean", "-DwarningAsError=true", "-o", "Bundle.olean", "Bundle.lean"],
    )
    P("Audit.lean").write_text(
        "import Bundle\n" + "".join("#print axioms " + n + "\n" for n in names)
    )
    axiom_gate(call("axioms", ["lean", "Audit.lean"]), names, spec["allowed_axioms"])

    # Real mutations against a reference type, with positive control.
    def check(src, log, valid):
        P("Mutation.lean").write_text("import Bundle\n" + src + "\n")
        return call(log, ["lean", "Mutation.lean"], valid)

    expected = "theorem test : ∀ m : Nat, 3 ≤ m → ∀ n : Nat, Positive.Runs.pulse m (n+m) = !(Positive.Runs.pulse m n) := "
    check(expected + "Positive.Runs.target", "control", True)
    bad = check(
        "theorem stub : True := True.intro\n" + expected + "stub", "true", False
    )
    need("type mismatch" in bad.lower() and "stub" in bad, "stub reason")
    injected = check(
        "axiom forged : False\n" + expected + "False.elim forged\n#print axioms test",
        "extra",
        True,
    )
    need("forged" in injected, "extra reason")
    try:
        axiom_gate(injected, ["test"], spec["allowed_axioms"])
    except ValueError as exc:
        need(str(exc) == "axiom violation", "extra failure")
    else:
        raise ValueError("extra axiom escaped")
    exp = P("theorem.ndjson")
    with exp.open("wb") as f:
        subprocess.run(
            ["leanexport", "Bundle", "--", *names, *P("extras").read_text().split()],
            stdout=f,
            check=True,
            timeout=240,
        )
    need(b"sorryAx" not in exp.read_bytes(), "admission")
    index = {0: ""}
    found = set()
    for line in exp.read_bytes().splitlines():
        ob = json.loads(line)
        if "in" in ob and "str" in ob:
            a = ob["str"]
            index[ob["in"]] = (index.get(a["pre"], "?") + "." + a["str"]).strip(".")
        if "thm" in ob:
            found.add(index.get(ob["thm"]["name"]))
    need(set(names) <= found, "missing exported theorem")
    shutil.copy(exp, folder / exp)
    probes = replay(folder)
    need(all(a for a, _ in probes.values()), "intact export replay")
    passed = {k: False for k in spec["required"]}
    for k in ("frozen", "axiomAudit", "trueKilled", "axiomKilled"):
        passed[k] = True
    for k, (accept, reject) in probes.items():
        passed[k] = accept and reject
    probe = [
        "bwrap",
        "--unshare-net",
        "--ro-bind",
        "/",
        "/",
        "--",
        sys.executable,
        "-I",
        "-c",
        "import errno,sys\ntry: open('Bundle.lean','r+b')\nexcept OSError as e: sys.exit(0 if e.errno==errno.EACCES else 2)\nsys.exit(3)",
    ]
    try:
        p = subprocess.run(probe, check=False, capture_output=True, timeout=15)
        (folder / "sandbox.log").write_bytes(p.stderr)
        report["probe_exit"] = p.returncode
    except (OSError, subprocess.TimeoutExpired):
        report["probe_exit"] = None
    # A probe alone never establishes isolation of this diagnostic execution.
    cases = "\n".join("  | ." + k + " => " + str(v).lower() for k, v in passed.items())
    P("Decision.lean").write_text(
        "import Bundle\nopen Gate\ndef observed : Check → Bool\n"
        + cases
        + "\nexample : eligible observed = false := by decide\n"
    )
    call("decision", ["lean", "Decision.lean"])
    shutil.copy("Decision.lean", folder)
    report.update(
        export=sha(exp.read_bytes()),
        diagnostic="PASS",
        gates=passed,
        replays=probes,
        missing=[k for k, v in passed.items() if not v],
    )


def main():
    _, mode, anchor, path, out = sys.argv
    need(mode in ["replay", "promote"], "mode")
    folder = P(out).resolve()
    folder.mkdir(exist_ok=False)
    report = {
        "contract": anchor,
        "mode": mode,
        "diagnostic": "UNKNOWN",
        "promotion": "UNKNOWN",
        "blind": False,
    }
    try:
        spec = freeze(anchor)
        raw = read(P(path))
        score = evaluate(spec, raw)
        report.update(
            submission=sha(raw),
            tools={
                c: sha((binpath / c).read_bytes())
                for c in ["lean", "leanexport"] + [v.split()[0] for v in cmds.values()]
            },
        )
        with tempfile.TemporaryDirectory() as tmp:
            for name, h in spec["files"].items():
                p = P(tmp) / name
                p.parent.mkdir(parents=True, exist_ok=True)
                data = read(root / name)
                need(sha(data) == h, "snapshot")
                p.write_bytes(data)
            os.chdir(tmp)
            os.environ.clear()
            os.environ.update(
                HOME=tmp, PATH=str(binpath) + ":/usr/bin:/bin", LEAN_PATH=tmp
            )
            run(spec, report, folder)
        report.update(coverage=score)
    except (ValueError, OSError, TypeError, KeyError, subprocess.SubprocessError) as e:
        report["error"] = str(e)
    report["evidence"] = {p.name: sha(p.read_bytes()) for p in sorted(folder.iterdir())}
    s = json.dumps(report, sort_keys=True, indent=2)
    (folder / "receipt.json").write_text(s + "\n")
    print(s)
    return 0 if mode == "replay" and report["diagnostic"] == "PASS" else 2


if __name__ == "__main__":
    binpath = P(shutil.which("lean")).resolve().parent if shutil.which("lean") else None
    sys.exit(main())
