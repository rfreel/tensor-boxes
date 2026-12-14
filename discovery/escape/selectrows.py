from tables import tables
import re, math, json, hashlib
from pathlib import Path

seen = {2, 12, 18, 38, 50, 62, 72, 79, 92, 98, 104, 140, 144, 174}


def pool():
    for r in next(tables("evidence/source.html"))[1:]:
        if not r[1].isdigit() or not re.match(r"1(?:,| )", r[4]) or r[3]:
            continue
        b, k = int(r[0]), int(r[1])
        if b not in seen and b % 2 == 0 and math.gcd(k + 1, b - 1) == 1:
            yield [b, k, 1]


if __name__ == "__main__":
    print("eligible", len(list(pool())))
    if Path("seed.txt").exists():
        seed = Path("seed.txt").read_text()
        rows = sorted(
            pool(), key=lambda x: hashlib.sha256((seed + str(x)).encode()).digest()
        )
        Path("new.json").write_text(json.dumps(rows[:4]))
        print(rows[:4])
