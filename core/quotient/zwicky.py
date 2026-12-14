"""Tensor-valued morphological boxes over Q. Run with Python 3.10+.

A port is (space name, dimension, variance). Use +1 for a vector factor
and -1 for its dual. The space name identifies the basis and units too.
Coordinates are flat, last index fastest. Each chart row maps option names
to tensors. assemble receives selected tensors in row order. Use different
wire names for distinct connections, even for isomorphic spaces.
"""

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod


@dataclass(frozen=True)
class Tensor:
    ports: tuple
    data: tuple

    def __post_init__(self):
        if type(self.ports) is not tuple or type(self.data) is not tuple:
            raise TypeError("use tuples")
        for p in self.ports:
            if type(p) is not tuple or len(p) != 3:
                raise ValueError("invalid port")
            name, n, v = p
            if (
                type(name) is not str
                or not name
                or type(n) is not int
                or n < 1
                or type(v) is not int
                or v not in (-1, 1)
            ):
                raise ValueError("invalid space or variance")
        if len(self.data) != prod(p[1] for p in self.ports):
            raise ValueError("wrong coordinate count")
        if any(type(x) not in (int, Fraction) for x in self.data):
            raise TypeError("use exact rational coordinates")

    def at(self, *index):
        k = 0
        for i, (_, n, _) in zip(index, self.ports, strict=True):
            if type(i) is not int or not 0 <= i < n:
                raise IndexError(i)
            k = k * n + i
        return self.data[k]

    def contract(self, other, i, j):
        """Pair self factor i with other factor j. Keep remaining ports in order."""
        a, n, v = self.ports[i]
        if other.ports[j] != (a, n, -v):
            raise ValueError("incompatible factors")
        i %= len(self.ports)
        j %= len(other.ports)
        left = self.ports[:i] + self.ports[i + 1 :]
        ports = left + other.ports[:j] + other.ports[j + 1 :]
        vals = []
        for idx in product(*(range(p[1]) for p in ports)):
            x, y = idx[: len(left)], idx[len(left) :]
            vals.append(
                sum(
                    self.at(*x[:i], k, *x[i:]) * other.at(*y[:j], k, *y[j:])
                    for k in range(n)
                )
            )
        return Tensor(ports, tuple(vals))


def box(rows, assemble, allowed=lambda key: True):
    """Return the admissible configuration map. Missing keys are excluded."""
    rows = tuple(rows)
    if not rows or any(not r for r in rows):
        raise ValueError("empty chart or row")
    for row in rows:
        if any(not isinstance(t, Tensor) for t in row.values()):
            raise TypeError("expected tensor")
        if len({t.ports for t in row.values()}) != 1:
            raise ValueError("inconsistent row signature")
    result = {}
    signature = None
    for key in product(*rows):
        ok = allowed(key)
        if type(ok) is not bool:
            raise TypeError("expected boolean constraint")
        if ok:
            t = assemble(*(r[k] for r, k in zip(rows, key, strict=True)))
            if not isinstance(t, Tensor) or (
                signature is not None and t.ports != signature
            ):
                raise ValueError("inconsistent output")
            signature = t.ports
            result[key] = t
    return result


V = ("xy", 2, 1)
D = ("xy", 2, -1)
I = Tensor((V, D), (1, 0, 0, 1))
S = Tensor((V, D), (0, 1, 1, 0))
P = Tensor((V, D), (1, 0, 0, 0))
Z = Tensor((V, D), (0, 0, 0, 0))
rows = ({"keep": I, "swap": S}, {"both": I, "x": P, "none": Z})


def compose(a, b):
    return b.contract(a, 1, 0)


def check():
    cells = box(rows, compose)
    if len(cells) != 6:
        raise AssertionError("incomplete")
    for (first, second), t in cells.items():
        for x, y in product(range(-2, 3), repeat=2):
            u, v = (x, y) if first == "keep" else (y, x)
            expected = {"both": (u, v), "x": (u, 0), "none": (0, 0)}[second]
            if t.contract(Tensor((V,), (x, y)), 1, 0).data != expected:
                raise AssertionError((first, second, x, y))
    forbidden = ("swap", "none")
    reduced = box(rows, compose, lambda k: k != forbidden)
    if (
        reduced != {k: v for k, v in cells.items() if k != forbidden}
        or reduced["keep", "none"] != Z
    ):
        raise AssertionError("mask")
    for bad in (
        lambda: Tensor((V, D), (1,)),
        lambda: I.contract(S, 0, 0),
        lambda: I.contract(Tensor((("uv", 2, 1),), (1, 2)), 1, 0),
        lambda: box(({"a": I, "b": Tensor((D, V), I.data)},), lambda t: t),
    ):
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")
    for key, t in cells.items():
        print(key, t.data)


if __name__ == "__main__":
    check()
