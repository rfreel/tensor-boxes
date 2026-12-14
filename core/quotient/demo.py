"""Run both the original box and a large parity example."""

from time import perf_counter

from symbolic import Box, nodes
from zwicky import I, S, compose, rows


def main():
    small = Box((2, 3))
    obs = small.tensors([tuple(r.values()) for r in rows], compose)
    print("original static", small.solve(obs).history)
    print(
        "original with reset", small.solve(obs, [(small.x[0], small.const(0))]).history
    )
    n = 120
    start = perf_counter()
    b = Box([2] * n)
    # A bit contributes a swap exactly when the sensor reads its position.
    obs = b.tensors([(I, S) if i % 3 == 0 else (I, I) for i in range(n)], compose)
    rotate = b.x[1:] + b.x[:1]
    q = b.solve(obs, [rotate])
    if q.history != (2, 4, 8):
        raise RuntimeError(q.history)
    print(
        "configurations",
        2**n,
        "refinement",
        q.history,
        "classifier nodes",
        len(nodes(q.classifier)),
        "all allocated",
        len(b.unique),
        "seconds",
        perf_counter() - start,
    )
    print("quotient", [(t.data, a) for t, a in zip(q.outputs, q.transitions)])
    return b, q


if __name__ == "__main__":
    main()
