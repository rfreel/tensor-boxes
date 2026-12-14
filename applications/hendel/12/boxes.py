"""Exact bounded-order square search on the infinite word, using recursive tensor boxes."""

from time import perf_counter

from symbolic import Box
from zwicky import I, S, compose


def require(condition):
    if not condition:
        raise AssertionError("check failed")


def machine(m):
    # Identity and swap carry even and odd parity. A completed window
    # contracts the parity matrix with a swap. Zero resets only the tail.
    box = Box([2, m])
    p, t = box.x
    obs = box.row(0, (I, S))
    factor = box.row(1, [I] * (m - 1) + [S])
    updated = box.lift(compose, obs, factor)
    actions = [
        (p, box.const(0)),
        (
            box.lift(lambda x: (I, S).index(x), updated),
            box.lift(lambda i: min(i + 1, m - 1), t),
        ),
    ]
    q = box.solve(obs, actions)
    return q, box.at(q.classifier, (0, 0))


def adjacent(q, root):
    # All sibling pairs, then last child of left / first child of right.
    seen = {root}
    todo = [root]
    while todo:
        for v in q.transitions[todo.pop()]:
            if v not in seen:
                seen.add(v)
                todo.append(v)
    pairs = {q.transitions[i] for i in seen}
    todo = list(pairs)
    while todo:
        a, b = todo.pop()
        x = q.transitions[a][1], q.transitions[b][0]
        if x not in pairs:
            pairs.add(x)
            todo.append(x)
    return pairs


def expand(q, length):
    words = [t.data[1] for t in q.outputs]
    w = 1
    while w < length:
        words = [words[i] | (words[j] << w) for i, j in q.transitions]
        w *= 2
    return words, w


def starts(bits, n, k):
    # Each bit is a potential start. Intersect runs of 2^j matching
    # positions according to the binary expansion of the required length.
    same = ~(bits ^ (bits >> k)) & ((1 << (n - k)) - 1)
    out = (1 << (n - 2 * k + 1)) - 1
    used = 0
    width = 1
    while width <= k and out:
        if k & width:
            out &= same >> used
            used += width
        width *= 2
        if width <= k:
            same &= same >> (width // 2)
    return out


def discover(m, limit):
    q, root = machine(m)
    pairs = adjacent(q, root)
    words, w = expand(q, 2 * limit)
    blocks = {words[i] | (words[j] << w) for i, j in pairs}
    found = set()
    for k in range(1, limit + 1):
        if any(starts(block, 2 * w, k) for block in blocks):
            found.add(k)
    return found, len(q.outputs), len(pairs), w


def expected(m, limit):
    # Use the binary forms in the original table, independently of subtraction.
    near = {int("1" * i + "0" * (m - 1 - i) + "1", 2) for i in range(m)} | {
        int("1" + "0" * (m - 1) + "1", 2)
    }
    return {
        k
        for k in range(1, limit + 1)
        if k < 2 ** (m - 1) or k in near or k.bit_count() == 1
    }


if __name__ == "__main__":
    total = 0
    for m in range(3, 11):
        start = perf_counter()
        limit = 4 * (1 << m)
        actual, n, p, w = discover(m, limit)
        target = expected(m, limit)
        require(actual == target)
        total += limit
        print(
            m,
            limit,
            n,
            p,
            w,
            len(actual),
            sorted(k for k in actual if k >= 1 << (m - 1)),
            round(perf_counter() - start, 5),
            flush=True,
        )
    print("orders tested", total)
