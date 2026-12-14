import concurrent.futures
import json
import re
import subprocess
from pathlib import Path

P = Path
cmds = {
    "leanDefault": "leanchecker --from-export",
    "paranoid": "leanchecker-paranoid --from-export",
    "lean4lean": "lean4lean --import",
    "nanoda": "nanoda_bin",
    "conLeche": "con-leche --verified",
    "conRon": "con-ron --verified",
}


def replay(folder):
    f = P("theorem.ndjson")
    bad = P("invalid.ndjson")
    lines = f.read_text().splitlines()
    for j, line in enumerate(lines):
        obj = json.loads(line)
        if "thm" in obj:
            obj["thm"]["value"] = obj["thm"]["type"]
            lines[j] = json.dumps(obj, separators=(",", ":"))
            break
    else:
        raise ValueError("missing theorem")
    bad.write_text("\n".join(lines) + "\n")

    def run(k):
        outputs = []
        for path in (f, bad):
            arg = path.name
            if k == "nanoda":
                config = json.loads(P("nano.json").read_text())
                config["export_file_path"] = arg
                P("pretty.txt").touch()
                P("run.json").write_text(json.dumps(config))
                arg = "run.json"
            p = subprocess.run(
                cmds[k].split() + [arg],
                check=False,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                timeout=240,
            )
            log = p.stdout.decode(errors="replace")
            (folder / (k + "." + path.stem + ".log")).write_text(
                str(p.returncode) + "\n" + log
            )
            outputs.append((p.returncode, log))
        (rc, a), (err, b) = outputs
        return k, (
            rc == 0
            and bool(
                re.search(
                    r"accepts the solution|checked [1-9]\d* declarations|accepted [1-9]\d* declarations|Checked [1-9]\d* declarations with no errors",
                    a,
                )
            ),
            err == 1
            and "panic" not in b.lower()
            and bool(
                re.search(
                    r"rejects the solution|type mismatch|type error|does not match|failed to check|mismatch|not defeq|not definitionally equal",
                    b,
                    re.IGNORECASE,
                )
            ),
        )

    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        return dict(pool.map(run, cmds))


if __name__ == "__main__":
    P("tmp").mkdir(exist_ok=True)
    print(replay(P("tmp")))
