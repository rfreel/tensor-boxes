"""Independent scalar stream and first-failure bisection."""

import sys


def bisect(lo, hi, hit):
    if not hit(lo, hi):
        return None
    while hi - lo > 1:
        mid = lo + (hi - lo) // 2
        if hit(lo, mid):
            hi = mid
        else:
            lo = mid
    return lo


def audit(c, m, control=False):
    a, b = c["coeff"]
    delta = a * m + b
    N = 4 * m
    bits = [False]
    for n in range(N + max(m, delta)):
        on = (
            not control
            and c["model"] != "constant"
            and not (c["model"] == "delayed" and m >= 8)
        )
        bits.append(bits[-1] ^ (on and n % m == 0))

    def first(k):
        return bisect(
            0, N, lambda l, r: any(bits[t + k] == bits[t] for t in range(l, r))
        )

    n = first(delta)
    target = first(m)
    return dict(m=m, n=n, target_n=target, delta=delta, period=N)


def sweep(c):
    return [audit(c, m) for m in range(8, 13)]


if __name__ == "__main__":
    from quarantine import run

    sys.exit(0 if run(sys.argv[1]) else 1)
