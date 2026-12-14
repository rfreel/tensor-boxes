import random
import sys

from boxes import expand, machine, require, starts


def literal(m, n):
    pat = "1" * m
    s = f"{n:b}"
    return sum(s.startswith(pat, i) for i in range(len(s))) % 2


def run(seed):
    rng = random.Random(seed)
    total = 0
    windows = 0
    for _ in range(200):
        m = rng.randrange(3, 12)
        d = rng.randrange(4, 13)
        size = 1 << d
        q, r = machine(m)
        words, w = expand(q, size)
        direct = bytes(literal(m, i) for i in range(size))
        require(bytes((words[r] >> j) & 1 for j in range(size)) == direct and w == size)
        k = rng.randint(1, size // 2)
        bits = starts(words[r], w, k)
        for i in range(size - 2 * k + 1):
            require(
                bool((bits >> i) & 1)
                == (direct[i : i + k] == direct[i + k : i + 2 * k])
            )
            windows += 1
        total += size
    print("seed", seed, "prefixes", 200, "digits", total, "square starts", windows)


if __name__ == "__main__":
    run(int(sys.argv[1]))
