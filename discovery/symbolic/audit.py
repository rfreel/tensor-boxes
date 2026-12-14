import csv
import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path


def verify(x):
    if not x:
        raise ValueError("rejected")


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def manifest(d, f, alias=None):
    for l in (d / f).read_text().splitlines():
        h, p = l.split("  ", 1)
        verify(sha(d / (alias or {}).get(p, p)) == h)


def kernels(p):
    t = p.read_text()
    for k in [
        "Lean default",
        "Lean paranoid",
        "nanoda",
        "lean4lean",
        "con-leche",
        "con-ron",
    ]:
        verify(k + " kernel accepts the solution" in t)
    verify("Your solution is okay!" in t)
    verify("rejected the solution" not in t)


def data(d, f):
    return json.loads((d / (f + ".json")).read_text())


results = []
for name in [".", "Fresh", "Final"]:
    d = Path(name)
    for m in ["freeze", "targets", "discovery"]:
        manifest(d, m + ".sha256")
    if name != "Final":
        manifest(d, "direct.sha256", {"Invariants.lean": "direct.txt"})
        manifest(d, "transport.sha256")
    for t in [
        "synth.py",
        "render.py",
        "Kernel.lean",
        "Syntax.lean",
        "frame.py",
        "draw.py",
    ]:
        verify(sha(d / t) == sha(Path("Final") / t))
    for i in [1, 2]:
        kernels(d / "evidence" / f"pass{i}.log")
    verify(sha(d / "solution.ndjson") in (d / "evidence/export.log").read_text())
    verify("Export accepted" in (d / "evidence/export.log").read_text())
    verify("sorryAx" not in (d / "solution.ndjson").read_text())
    for mod in [
        "Syntax",
        "Kernel",
        "Inputs",
        "Guesses",
        "Goals",
        "Invariants",
        "Answers",
    ]:
        verify("sorry" not in (d / (mod + ".lean")).read_text())
    for t in data(d, "comparator")["theorem_names"]:
        axioms = [
            l
            for l in (d / "evidence/axioms.log").read_text().splitlines()
            if l.startswith("'" + t + "' ")
        ]
        verify(len(axioms) == 1)
        if "depends on axioms:" in axioms[0]:
            verify(
                set(axioms[0].split("[")[1].split("]")[0].split(", "))
                <= {"propext", "Classical.choice", "Quot.sound"}
            )
        else:
            verify("does not depend on any axioms" in axioms[0])
    for a in ["independent", "rank_audit"]:
        res = subprocess.check_output(["python", a + ".py"], cwd=d)
        verify(
            res
            == (
                d
                / "evidence"
                / ("rank.log" if a == "rank_audit" else "independent.log")
            ).read_bytes()
        )
    ranks = (d / "evidence/rank.log").read_text().splitlines()
    for i, (fam, c, r) in enumerate(
        zip(data(d, "families"), data(d, "certs"), ranks, strict=True)
    ):
        verify("tight True no lower degree True" in r)
        results.append(
            [
                name,
                "T" + str(i),
                fam,
                c["degree"],
                len(c["basis"]),
                len(c["polys"]),
                sum(
                    1
                    for line in (d / "evidence/axioms.log").read_text().splitlines()
                    if line.startswith("'T" + str(i) + ".")
                ),
            ]
        )
    print(
        name,
        len(data(d, "comparator")["theorem_names"]),
        "named theorems, two comparisons passed",
    )
kernels(Path("Final/evidence/extra.log"))
for word in ["statement do not match", "Illegal axiom detected"]:
    verify(word in Path("Final/evidence/negative.log").read_text())
verify("Replay passed" in Path("Final/evidence/replay.log").read_text())
verify("Lean controls passed" in Path("Final/evidence/damage.log").read_text())
manifest(Path("."), "first/freeze.sha256", {"draw.py": "first/draw.py"})
beacon = data(Path("evidence"), "beacon")
verify(
    int(hashlib.sha256(bytes.fromhex(beacon["signature"])).hexdigest(), 16)
    == int(Path("seed.txt").read_text())
)
with open("results.csv", "w") as f:
    w = csv.writer(f)
    w.writerow(
        [
            "batch",
            "name",
            "family",
            "lowest degree",
            "basis dimension",
            "retained generators",
            "named family theorems",
        ]
    )
    w.writerows(results)
print("final draw", *[r for r in results if r[0] == "Final"], sep="\n")
print("total incl. exploratory", len(results), Counter(r[2] for r in results))
