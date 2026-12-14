"""Produce inputs only. No solver imports, labels, certificates or expected answers."""

import json
import random
from pathlib import Path


def var(v, k):
    return dict(type="integer", min=0, max=k, initial=v)


def write(i, vs, steps, props):
    data = dict(
        schema_version="1.0",
        model=dict(
            id=f"ring{i}",
            variables=vs,
            transitions=[
                dict(id=f"move{j}", when=w, updates=u) for j, (w, u) in enumerate(steps)
            ],
        ),
        properties=[
            dict(id=k, type="invariant", expression=v) for k, v in props.items()
        ],
    )
    Path(f"input{i}.json").write_text(json.dumps(data, indent=2))


def mod(expr, n):
    return f"({expr}) if ({expr}) < {n} else ({expr}) - {n}"


def draw(seed):
    r = random.Random(seed)
    for i in range(2):
        m = r.sample([3, 4, 5, 6, 7, 8, 9, 10, 11], 1)[0]
        d = r.choice([2, 3, 4])
        write(
            i,
            dict(x=var(0, m - 1), y=var(1, m - 1), t=var(0, d - 1)),
            [("true", dict(x="y", y=mod("x+y", m), t=mod("t+1", d)))],
            dict(
                nonzero="x != 0 or y != 0",
                phase="x != 0 or t == 0",
                repeat="x != 0 or y != 1 or t == 0",
            ),
        )
    for i in range(2, 4):
        m = r.choice([4, 5, 6, 7, 8, 9])
        s = r.randrange(1, m)
        t = r.randrange(1, m)
        j = r.randrange(1, m)
        write(
            i,
            dict(x=var(0, m - 1), y=var(j, m - 1)),
            [
                ("true", dict(x=mod(f"x+{s}", m), y=mod(f"y+{s}", m))),
                ("true", dict(x=f"{m - 1}-x", y=f"{m - 1}-y")),
            ],
            dict(
                injective="x != y",
                ordered="x < y",
                avoid=f"x != {t}",
                orientation=f"y-x == {j} or y-x == {j - m}",
            ),
        )
    for i in range(4, 6):
        n = r.randrange(3, 8)
        left = r.randrange(0, n + 1)
        mid = r.randrange(0, n - left + 1)
        start = [left, mid, n - left - mid]
        names = ["x", "y", "z"]
        moves = [
            (f"{k} >= 2", {v: f"{v}-2" if v == k else f"{v}+1" for v in names})
            for k in names
        ]
        write(
            i,
            dict(zip(names, [var(a, n) for a in start], strict=True)),
            moves,
            dict(
                mass=f"x+y+z == {n}",
                positive="x != 0",
                collision="x != y or y != z",
                active="x >= 2 or y >= 2 or z >= 2",
            ),
        )


if __name__ == "__main__":
    draw(int(Path("seed.txt").read_text()))
