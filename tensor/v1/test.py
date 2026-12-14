import json
from fractions import Fraction
from pathlib import Path

from verify import axiom_gate, evaluate, freeze, need

p = Path
anchor = p("ROOT").read_text().strip()
spec = freeze(anchor)
data = p("example.jsonl").read_bytes()
rows = [json.loads(s) for s in data.splitlines()]


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return 1
    raise RuntimeError("mutant passed")


count = reject(freeze, "0" * 64)


def encode(rows):
    return b"".join((json.dumps(r) + "\n").encode() for r in rows)


count += reject(evaluate, spec, encode(rows[:-1]))
count += reject(evaluate, spec, encode(rows[1:] + rows[1:2]))
count += reject(evaluate, spec, data.replace(b'{"id":', b'{"id":"spoof","id":', 1))
for i, r in enumerate(rows):
    for patch in [
        {"side": "refute" if r["side"] == "prove" else "prove"},
        {"certificate": rows[i - 1]["certificate"]},
        {"passed": True},
        {"id": "forged"},
        {"side": "unknown"},
        {"certificate": "True"},
    ]:
        m = rows.copy()
        m[i] = {**r, **patch}
        count += reject(evaluate, spec, encode(m))
for ax in ["sorryAx", "Lean.ofReduceBool", "forged"]:
    count += reject(
        axiom_gate,
        "'test' depends on axioms: [" + ax + "]",
        ["test"],
        spec["allowed_axioms"],
    )
# Exhaust all abstention masks, independent exact score from per-row weights.
for mask in range(1 << len(rows)):
    batch = [
        r if mask >> i & 1 else {"id": r["id"], "side": "unknown", "certificate": None}
        for i, r in enumerate(rows)
    ]
    result = evaluate(spec, encode(batch))
    rates = []
    for f in ["clock", "digit"]:
        indexes = [
            i for i, r in enumerate(rows) if spec["tasks"][r["id"]]["family"] == f
        ]
        rates.append(sum(Fraction(mask >> i & 1, len(indexes)) for i in indexes))
    need(
        Fraction(result["development_score"]) == (3 * min(rates) + max(rates)) / 4,
        "score",
    )
    need(result["assigned"] == 7 and result["checked"] == mask.bit_count(), "count")
print("Rejected mutants", count, "abstention patterns", 1 << len(rows))
