"""Independent finite checks using literal overlapping substring counts."""

import hashlib
import json
import random
import sys
from pathlib import Path


def check(p):
    if not p:
        raise AssertionError("disagreement")


def raw(m, n):
    s = bin(n)[2:]
    return sum(s.startswith("1" * m, j) for j in range(len(s) - m + 1)) % 2


def word(m, b, k):
    return bytes(raw(m, b + j) for j in range(2 * k))


def verify(seed):
    print("seed", seed)
    rng = random.Random(seed)
    total = 0
    hits = 0
    for m in range(3, 10):
        n = rng.randrange(35000, 55000)
        s = bytes(raw(m, j) for j in range(n))
        prev = set()
        for t in range(7):
            k = 1 << (m - 1 + t)
            w = 2 * k
            occ = {b for b in range(n - w + 1) if s[b : b + k] == s[b + k : b + w]}
            total += n - w + 1
            hits += len(occ)
            if t:
                check(occ == {2 * b for b in prev if 2 * b + w <= n})
            else:
                check(all(len(set(s[b : b + w])) == 1 for b in occ))
            check(all(b % w == w - (1 << t) for b in occ))
            prev = occ
        print("all starts", m, n)
    print("comparisons", total, "squares", hits)
    for m, t in [(3, 5), (7, 6), (8, 5), (9, 6), (10, 5), (11, 5), (12, 5)]:
        k = 1 << (m - 1 + t)
        x = ((1 << (m + 1)) - 1) << t
        y = (((1 << (m - 1)) - 1) * (1 << (m + 3)) + (1 << (m + 2)) - 1) << t
        a, b = word(m, x, k), word(m, y, k)
        check(a[:k] == a[k:] and b[:k] == b[k:] and a[0] == 0 and b[0] == 1)
        check(all(i != j for i, j in zip(a, b, strict=True)))
        check(word(m, x + 1, k) != a)
        print("pair", m, t, k, hashlib.sha256(a + b).hexdigest())
    from discover import learn, scan

    fixed = json.loads(Path("candidates.json").read_text())["model"]
    held = [scan(m, 6) for m in range(8, 13)]
    check(json.loads(json.dumps(learn(held))) == fixed)
    print("same model on m=8..12, t=0..6")
    # Sample both admitted and excluded residues against the raw sequence.
    for item in held:
        m = item["m"]
        for row in item["rows"]:
            k = 1 << row["depth"]
            for r in (row["phase"][0], rng.randrange(2 * k)):
                b = rng.getrandbits(35) * 2 * k + r
                # A mismatch certifies a nonsquare. For a match check every bit.
                ok = all(raw(m, b + j) == raw(m, b + k + j) for j in range(k))
                if ok:
                    check(r in row["phase"])
                if row["t"]:
                    parent = b % 2 == 0 and all(
                        raw(m, b // 2 + j) == raw(m, b // 2 + k // 2 + j)
                        for j in range(k // 2)
                    )
                    check(ok == parent)
    print("pass")


if __name__ == "__main__":
    verify(int(sys.argv[1]))
