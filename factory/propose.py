"""Infer affine complement offsets by symbolic transition composition."""

import json
import shutil
import sys

from common import db, model, paths, seal
from symbolic import Box, QuotientBackend
from zwicky import I, S, WirePlan


def quotient(m, name):
    b = Box([m, 2])
    phase, bit = b.x
    flip = b.row(
        0,
        tuple(
            S
            if j == 0 and name != "constant" and not (name == "delayed" and m >= 8)
            else I
            for j in range(m)
        ),
    )
    obs = b.row(1, (I, S))
    nxt = b.lift(
        lambda v, w: (I, S).index(WirePlan((((0, 1), (1, 0)),)).run(v, w)), obs, flip
    )
    a = (b.lift(lambda x: (x + 1) % m, phase), nxt)
    return QuotientBackend.finite(b, obs, [a])


def offsets(m, name):
    q = quotient(m, name)
    cur = list(range(len(q.outputs)))
    answers = []
    for j in range(1, 5 * m + 1):
        cur = [q.transitions[v][0] for v in cur]
        if all(q.outputs[v] != q.outputs[i] for i, v in enumerate(cur)):
            answers.append(j)
    return answers


def run(i):
    with db.lock():
        xs = db.frozen(i)
        _, d = paths(i)
        db.check(db.state(xs) in ("Open", "Proposed"), "not open")
        name = model(i)
        bad = [r for r in xs if r["kind"] in ("counterexample", "control_failure")]
        attempts = sum(x["kind"] == "proposal" for x in xs)
        if attempts:
            db.check(
                bad
                and bad[-1]["index"]
                > max(x["index"] for x in xs if x["kind"] == "proposal"),
                "await falsification",
            )
        try:
            samples = {m: offsets(m, name) for m in range(3, 8)}
            viable = sorted(
                {
                    (v - u, 4 * u - 3 * v)
                    for u in samples[3]
                    for v in samples[4]
                    if v >= u and 4 * u >= 3 * v
                }
            )
            for a, b in viable:
                if all(m * a + b in vals for m, vals in samples.items()) and all(
                    x["coeff"] != [a, b] for x in bad
                ):
                    break
            else:
                raise ValueError("no remaining affine fit")
            if d.exists():
                old = d.parent / (i + ".attempt" + str(attempts))
                db.check(not old.exists(), "existing snapshot")
                shutil.move(d, old)
            d.mkdir()
            c = dict(model=name, grammar="affine", coeff=[a, b], fit=samples)
            (d / "candidate.json").write_text(json.dumps(c, sort_keys=True) + "\n")
            (d / "Generated.lean").write_text(
                f"def candidate (f : Nat → Nat → Bool) (m n : Nat) : Prop := f m (n + ({a}*m+{b})) = !(f m n)\n"
            )
            h = seal(d)
            (d / "synthesis.sha256").write_bytes(h)
        except Exception as e:
            db.add(i, "grammar_failure", grammar="affine", error=str(e))
            raise
        db.add(
            i,
            "proposal",
            "Proposed" if not attempts else None,
            synthesis=db.sha(h),
            grammar="affine",
            coeff=[a, b],
        )
        print(c)


if __name__ == "__main__":
    run(sys.argv[1])
