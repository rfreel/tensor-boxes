"""Synthesize candidate recurrence, congruence and observation invariants.
Inputs: a binary-output two-child machine factory and the square test.
No named witnesses, conjectured factor count or positions are supplied.
"""

import itertools
import json
from pathlib import Path

from boxes import adjacent, expand, machine, require, starts


def bits(x):
    while x:
        t = x & -x
        yield t.bit_length() - 1
        x -= t


def collision_depth(q):
    # Search every possible pair of incoming states. Synchronous suffixes
    # induce a descending relation. Test all binary output predicates.
    n = len(q.outputs)
    pairs = set(itertools.product(range(n), repeat=2))
    obs = [v.data[1] for v in q.outputs]
    log = []
    while True:
        allowed = []
        for mask in range(1, 15):

            def val(a, b, mask=mask):
                return (mask >> (2 * obs[a] + obs[b])) & 1

            if all(
                val(a, b) == val(i, j)
                for a, b in pairs
                for i, j in zip(q.transitions[a], q.transitions[b], strict=True)
            ):
                allowed.append(mask)
        log.append((len(pairs), allowed))
        if allowed:
            return len(log) - 1, log
        new = {
            z
            for a, b in pairs
            for z in zip(q.transitions[a], q.transitions[b], strict=True)
        }
        require(new < pairs)
        pairs = new


def scan(m, extra=4):
    q, r = machine(m)
    pairs = adjacent(q, r)
    d, rel = collision_depth(q)
    rows = []
    # For the first synchronized depth and its successors, exhaust
    # start residues using adjacent aligned blocks of width twice the order.
    for depth in range(d, d + extra + 1):
        k = 1 << depth
        words, width = expand(q, 2 * k)
        offsets = set()
        factors = set()
        for a, b in pairs:
            raw = words[a] | (words[b] << width)
            for off in bits(starts(raw, 2 * width, k) & ((1 << width) - 1)):
                offsets.add(off)
                factors.add((raw >> off) & ((1 << width) - 1))
        require(offsets and factors)
        widthmask = (1 << width) - 1
        # Search for the shortest prefix distinguishing all words.
        shortest = next(
            i
            for i in range(width + 1)
            if len({f & ((1 << i) - 1) for f in factors}) == len(factors)
        )
        rows.append(
            dict(
                m=m,
                t=depth - d,
                depth=depth,
                states=len(q.outputs),
                phase=sorted(offsets),
                words=len(factors),
                key=shortest,
                constant=all(f in (0, widthmask) for f in factors),
                normalized=len({f ^ (widthmask if f & 1 else 0) for f in factors}),
            )
        )
    return dict(m=m, relations=rel, rows=rows)


def expr(a, b):
    return (
        ("m" if a == 1 else str(a) + "*m")
        + ("+" if b > 0 else "")
        + (str(b) if b else "")
    )


def learn(data):
    rows = [r for d in data for r in d["rows"]]
    # Fit a small affine grammar and a signed dyadic offset from either edge.
    depths = [
        (a, b)
        for a in range(4)
        for b in range(-5, 6)
        if all(a * r["m"] + b == r["depth"] - r["t"] for r in rows)
    ]
    require(len(depths) == 1)
    phases = [
        (edge, sgn, a, b)
        for edge, sgn, a, b in itertools.product(
            [0, 1], [-1, 1], range(4), range(-3, 4)
        )
        if all(
            a * r["t"] + b >= 0
            and r["phase"] == [edge * (2 << r["depth"]) + sgn * (1 << (a * r["t"] + b))]
            for r in rows
        )
    ]
    require(len(phases) == 1)
    # The predicate agreeing on the diagonal and separating unequal bits.
    pred = set.intersection(*(set(d["relations"][-1][1]) for d in data))
    require(pred)
    key = max(r["key"] for r in rows)
    # Search a Boolean expression grammar on the parent occurrence and
    # the parity of the new start. Rows are exact over all positions.
    features = []
    for item in data:
        for r, s in itertools.pairwise(item["rows"]):
            w = 2 << r["depth"]
            for a in range(2 * w):
                features.append((a % 2, (a // 2) % w in r["phase"], a in s["phase"]))
    # Residues by themselves express necessary alignment, not occurrence.
    truth = {tuple(x) for x in features}
    require(len(truth) == 4)
    table = sum(1 << (2 * i + int(b)) for i, b, y in truth if y)
    return dict(
        sync=expr(*depths[0]),
        stable_predicates=sorted(pred),
        phase=phases[0],
        alignment_mask=table,
        word_counts=sorted({r["words"] for r in rows}),
        key=key,
        seed_constant=all(r["constant"] for r in rows if not r["t"]),
        normalized=max(r["normalized"] for r in rows),
    )


def emit(model):
    d = model["sync"]
    edge, sign, a, b = model["phase"]
    offset = expr(a, b).replace("m", "t")
    bound = (
        ("2*k" if edge else "0") + (" + " if sign > 0 else " - ") + "2^(" + offset + ")"
    )
    # Emit the actual candidates that the subsequent proof has to discharge.
    body = "import Markers\nnamespace Runs\n"
    body += f"def depth (m : Nat) := {d}\n"
    body += f"def phase (k t : Nat) := {bound}\n"
    body += f"def keyWidth := {model['key']}\n"
    if model["seed_constant"]:
        body += "def Flat (m b k : Nat) := ∀ j, j < 2*k → seq m (b+j) = seq m b\n"
    if 9 in model["stable_predicates"]:
        body += "def Stable (m x y : Nat) := ∀ a, a < 2 → (seq m (2*x+a) = seq m (2*y+a) ↔ seq m x = seq m y)\n"
    if model["normalized"] == 1:
        body += "def Normal (m x y k : Nat) := ∀ j, j < 2*k → (seq m (x+j) = seq m (y+j) ↔ seq m x = seq m y)\n"
    if model["alignment_mask"] == 2:
        body += "def Descent (m b k : Nat) := Square m b (2*k) ↔ b%2 = 0 ∧ Square m (b/2) k\n"
    body += "end Runs\n"
    return body


if __name__ == "__main__":
    train = [scan(m) for m in range(3, 8)]
    model = learn(train)
    print(model)
    Path("Generated.lean").write_text(emit(model))
    Path("candidates.json").write_text(
        json.dumps(dict(model=model, training=train), indent=2) + "\n"
    )
