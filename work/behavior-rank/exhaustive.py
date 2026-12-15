from collections import Counter
from itertools import product

from agreement import agreement, measure
from machine import Machine
from observable import minimize
from verify_code import verify


def run():
    # Truth vectors for 0, x0, x1, x0+x1 and their complements at raw inputs 0,1,2,3.
    table = (0b0000, 0b1010, 0b1100, 0b0110, 0b1111, 0b0101, 0b0011, 0b1001)
    values = [[truth >> x & 1 for x in range(4)] for truth in table]
    actions = list(product(range(8), repeat=2))
    next_state = {
        a: [values[a[0]][x] + 2 * values[a[1]][x] for x in range(4)] for a in actions
    }
    counts = Counter()
    for bit, a, b in product(range(8), actions, actions):
        source = Machine(2, (bit,), (a, b))
        c = minimize(source)
        k = verify(source, c)
        edges = list(zip(next_state[a], next_state[b], strict=True))
        out = values[bit]
        K = agreement(out, edges)
        labels = [c.encode(i) for i in range(4)]
        if measure(out, edges) != (1 << k, k):
            raise ValueError("rank")
        for i, l in enumerate(labels):
            if out[i] != c.machine.read(l) or K[i] != [int(l == j) for j in labels]:
                raise ValueError("read or kernel")
            for u in (0, 1):
                if c.machine.step(l, u) != labels[edges[i][u]]:
                    raise ValueError("action")
        counts[k] += 1
    print(
        "n=2 all affine one-bit sensors and ordered pairs of affine commands",
        counts,
        sum(counts.values()),
    )


if __name__ == "__main__":
    run()
