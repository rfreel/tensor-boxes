"""Destructive tests only in temporary copies. No publication key is created."""

import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from promote import authorize
from stage import author

import ledger as db

sys.path.append(str(db.R / "factory"))
from fractions import Fraction as Q

from falsify import audit, bisect
from propose import offsets
from symbolic import QuotientBackend
from zwicky import I, S, WirePlan


def rejects(f, msg):
    try:
        f()
    except ValueError as e:
        db.check(msg in str(e), str(e))
        return
    raise RuntimeError("mutant survived: " + msg)


def main():
    db.check(
        WirePlan((((0, 1), (1, 0)), ((0, 0), (1, 1)))).run(I, I).data == (Q(2),),
        "multi",
    )
    rejects(
        lambda: WirePlan((((0, 1), (1, 0)), ((0, 1), (1, 0)))).run(I, S), "endpoint"
    )
    q = QuotientBackend.linear([[1, 0, 0]], [[[0, Q(1, 3), 0], [1, 0, 0], [0, 0, 1]]])
    db.check(q == ((1, 0, 0), (0, 1, 0)), "linear quotient")
    rejects(lambda: QuotientBackend.linear([[1.0]], []), "exact")
    for m in range(3, 13):
        db.check(offsets(m, "pulse") == [m, 3 * m, 5 * m], "independent cycle")
        db.check(
            audit(dict(coeff=[1, 0], model="pulse"), m, True)["n"] == 0, "constant"
        )
    for n in range(1, 40):
        for j in range(n):
            db.check(bisect(0, n, lambda a, b: a <= j < b) == j, "dyadic bisection")
    for i in ["pulse", "pulse_delayed"]:
        xs = db.frozen(i)
        xs = xs + [dict(kind="draft", author=author())]
        rejects(lambda: authorize(i, xs, "0" * 40), "same drafter")
    with tempfile.TemporaryDirectory() as t:
        p = Path(t)
        for f in ("ledger", "lean", "harness", "factory"):
            shutil.copytree(
                db.R / f, p / f, ignore=shutil.ignore_patterns(".lake", "__pycache__")
            )
        shutil.copy(db.R / "LEDGER.md", p)

        def run(*args, err=None):
            r = subprocess.run(
                [sys.executable, *args], cwd=p, text=True, capture_output=True
            )
            db.check(
                (
                    r.returncode == 0
                    if err is None
                    else r.returncode != 0 and err in r.stderr
                ),
                r.stderr[-800:],
            )
            return r.stdout

        def mutate(name, extra, needle):
            path = p / name
            b = path.read_bytes()
            path.write_bytes(b + extra)
            run("harness/check.py", err=needle)
            path.write_bytes(b)

        new = p / "lean/challenges/trial"
        new.mkdir()
        for filename in ["Challenge.lean", "model.json", "audit.md", "comparator.json"]:
            shutil.copy(p / "lean/challenges/pulse" / filename, new / filename)
        run("harness/ledger.py", "freeze", "trial")
        run("factory/cycle.py", "trial")
        run("harness/stage.py", "begin", "trial")
        root = "staging" if (p / "lean/staging/pulse").exists() else "proved"
        for name in ("Algebra", "Seed", "Lift", "Solution"):
            shutil.copy(p / f"lean/{root}/pulse/{name}.lean", p / "lean/staging/trial")
        run("harness/stage.py", "finish", "trial")
        mutate("lean/challenges/trial/Challenge.lean", b"--drift", "mutated challenge")
        mutate("ledger/observations.jsonl", b"{}\n", "index")
        mutate("lean/staging/trial/Solution.lean", b"\n-- sorry", "prohibited")
        mutate("factory/candidates/trial/Generated.lean", b"--drift", "candidate drift")
        run("harness/ledger.py", "freeze", "trial", err="already used")
        before = run("harness/ledger.py", "wake")
        shutil.rmtree(p / "ledger/summaries")
        run("harness/ledger.py", "rebuild")
        db.check(before == run("harness/ledger.py", "wake"), "cache")
        for _ in range(9):
            run("harness/stage.py", "fail", "trial", "simulated failure")
            run("harness/stage.py", "begin", "trial")
            run("harness/stage.py", "finish", "trial")
        run("harness/stage.py", "fail", "trial", "last")
        run("harness/stage.py", "begin", "trial", err="invalid lifecycle")
        db.check("trial Escalated" in run("harness/check.py"), "retry cap")
    print(
        "PASS wiring, rational and finite quotients, controls, bisection, reviewer isolation, drift, rebuild, ten-attempt escalation"
    )


if __name__ == "__main__":
    main()
