"""Independent dense contraction of the matrices in the proof, using exact algebra."""

import json
from fractions import Fraction
from pathlib import Path

from sympy import Matrix, eye
from sympy import kronecker_product as kron


def read(name):
    data = (Path(__file__).parent / name).read_text()
    return [
        Matrix(json.loads(line.split(":=")[1]))
        for line in data.splitlines()
        if line.startswith("def Path.f")
    ]


def verify(ms):
    a, b, c, d = ms
    if not all(x.shape == (4, 4) and x.det() != 0 for x in ms):
        raise ValueError("shape or determinant")
    v = Matrix([1, 0, 0, 1])
    g = 2 * eye(4) + 9 * v * v.T
    p = [
        8 * (i // 2) + 4 * (j // 2) + 2 * (i % 2) + j % 2
        for i in range(4)
        for j in range(4)
    ]
    w = kron(a, b) * kron(g, g).extract(p, p) * kron(c, d).T
    product = Fraction(1)
    for x in [w.reshape(4, 64), w, w.reshape(64, 4).T]:
        r = x * x.T
        product *= Fraction(int((r * r).trace()), int(r.trace()) ** 2)
    if product * 88 >= 1:
        raise ValueError("collision threshold")
    return product


ms = read("Whole.lean")
assert ms == read("Full/Spec.lean") == read("Spec.lean")
print("determinants", [m.det() for m in ms])
print("inverse collision product", 1 / verify(ms))
for bad in [[eye(4)] * 4, [ms[0], ms[2], ms[1], ms[3]], [ms[0] * 0, *ms[1:]]]:
    try:
        verify(bad)
    except ValueError as e:
        print("rejected", e)
    else:
        raise RuntimeError("bad control")
