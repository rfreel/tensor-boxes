import json
import re
from hashlib import sha256
from math import gcd
from pathlib import Path

from tables import tables


def pool():
    for r in next(tables("evidence/source.html"))[1:]:
        if r[1].isdigit() and not r[3] and re.fullmatch(r"\d+ \([\d.]+[KM]\)", r[4]):
            b, k, u = int(r[0]), int(r[1]), int(r[4].split()[0])
            if b > 2 and 0 < u < k and gcd((k + 1) * (u + 1), b - 1) == 1:
                yield [b, k, u]


if __name__ == "__main__":
    print(len(list(pool())))
    if Path("seed.txt").exists():
        seed = Path("seed.txt").read_text()

        def order(v):
            return sha256((seed + str(v)).encode()).hexdigest()

        rows = sorted(pool(), key=order)
        print(rows)
        Path("draw.json").write_text(json.dumps(rows[:4]))
        from filter import D, classes

        groups = {
            c: sorted([i for i, s in D.items() if c in set(classes(s))], key=order)
            for c in ("strict", "strictmod", "double")
        }
        Path("oeis.json").write_text(json.dumps({c: g[:4] for c, g in groups.items()}))
        print(Path("oeis.json").read_text())
