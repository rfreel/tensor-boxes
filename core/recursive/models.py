"""Serializable example language. A leaf has one tensor row and two input maps."""

from regions import contextualize, join, leaf
from symbolic import Box
from zwicky import D, I, S, Tensor, V, compose


def compile_tree(spec):
    def build(s):
        if "values" in s:
            n = len(s["values"])
            b = Box([n])
            obs = b.row(0, [Tensor((V, D), tuple(v)) for v in s["values"]])
            return leaf(b, obs, [(b.row(0, p),) for p in s["moves"]])
        left = build(s["left"])
        right = build(s["right"])

        def route(a, x, y):
            index = 4 * a + 2 * (x.data[0] % 2) + y.data[0] % 2
            v = s["wire"][index]
            return v // 2, v % 2

        def sensor(x, y):
            z = compose(x, y)
            if s["sensor"] == "matrix":
                return z
            if s["sensor"] == "bit":
                return (I, S)[z.data[1] % 2]
            if s["sensor"] == "left":
                return x
            raise ValueError("sensor")

        return join(left, right, 2, sensor, route)

    return contextualize(build(spec))


def wave(depth):
    if depth == 0:
        return {
            "values": [I.data, I.data, S.data, S.data],
            "moves": [[0, 2, 1, 3], [1, 3, 0, 2]],
        }
    # m00 = 1 - visible, so XOR is unchanged when both inputs are complemented.
    return {
        "left": wave(depth - 1),
        "right": wave(depth - 1),
        "sensor": "matrix",
        "wire": [0, 3, 3, 0, 2, 1, 1, 2],
    }
