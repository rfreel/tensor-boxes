"""Exact specialization of the parent Machine / Code interface."""
from machine import Code, Machine
from verify_code import verify


def divide(a, b):
    """GF(2)[X] division of unsigned masks."""
    if a < 0 or b <= 0:
        raise ValueError("expected nonnegative dividend and positive divisor")
    q = 0
    while (j := a.bit_length() - b.bit_length()) >= 0:
        q |= 1 << j
        a ^= b << j
    return q, a


def gcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
    return a


def rotation(n):
    if type(n) is not int or n < 1:
        raise ValueError("positive dimension required")
    return tuple(1 << ((i + 1) % n) for i in range(n))


def compile_rotation(source: Machine):
    """Return (common divisor, verified Code). Each row is a real probe."""
    n = source.n
    if source.actions != (rotation(n),):
        raise ValueError("requires exactly the unit rotation")
    mask = (1 << n) - 1
    g = (1 << n) | 1
    probes, rows = [], []

    def shift(r):
        return ((r << 1) & mask) | (r >> (n - 1))

    for bit, s in enumerate(source.output):
        r = s & mask
        prev, g = g, gcd(g, r)
        for t in range(prev.bit_length() - g.bit_length()):
            probes.append(((0,) * t, bit))
            rows.append(r)
            r = shift(r)
    k = len(rows)
    # The GCD chain has already chosen the basis. Triangularize only to
    # translate these actual probes into the parent certificate format.
    pivots = {}

    def reduce_row(r):
        c = 0
        while r and (j := r.bit_length() - 1) in pivots:
            b, v = pivots[j]
            r ^= b
            c ^= v
        return r, c

    for i, r in enumerate(rows):
        b, c = reduce_row(r)
        if not b:
            raise ArithmeticError("dependent probes")
        pivots[b.bit_length() - 1] = b, c ^ (1 << i)

    def coords(r):
        b, c = reduce_row(r & mask)
        if b:
            raise ArithmeticError("row outside span")
        return c | ((r >> n) << k)

    section = [0] * k
    for p, (row, combo) in sorted(pivots.items()):
        for i, x in enumerate(section):
            if ((x & row).bit_count() ^ (combo >> i)) & 1:
                section[i] |= 1 << p
    small = Machine(k, tuple(map(coords, source.output)),
                    (tuple(coords(shift(r)) for r in rows),))
    code = Code(n, tuple(rows), small, tuple(probes), tuple(section))
    verify(source, code)
    return g, code


def from_record(source, code, record):
    """Validate a full period and recover the label without the hidden state."""
    if len(record) != source.n or any(type(y) is not int for y in record):
        raise ValueError("expected n packed readings")
    label = sum((((record[len(w)] ^ source.read(0)) >> bit) & 1) << i
                for i, (w, bit) in enumerate(code.probes))
    z = label
    for y in record:
        if code.machine.read(z) != y:
            raise ValueError("inconsistent readings")
        z = code.machine.step(z, 0)
    return label


def query(code, label, a):
    """Return (parity, None) or (None, two indistinguishable states)."""
    n = code.source_width
    if type(a) is not int or not 0 <= a < 1 << n:
        raise ValueError("expected a linear mask")
    x = code.realize(label)
    # I - section * encoder projects onto the unobservable differences.
    for j in range(n):
        e = 1 << j
        d = e ^ code.realize(code.encode(e))
        if (a & d).bit_count() & 1:
            return None, (x, x ^ d)
    return (a & x).bit_count() & 1, None


def canonical(source, g):
    """Build the C label's readout, step and right inverse for a known GCD.

    Caller passes the divisor from compile_rotation. These basis rows can
    combine several probes, so this is deliberately not a parent Code.
    """
    n = source.n
    k = n + 1 - g.bit_length()
    h, rem = divide((1 << n) | 1, g)
    if rem or source.actions != (rotation(n),):
        raise ValueError("invalid modulus divisor or action")

    def readout(s):
        q, r = divide(s & ((1 << n) - 1), g)
        if r:
            raise ValueError("not a common divisor")
        return q | ((s >> n) << k)

    action = tuple(1 << i for i in range(1, k))
    if k:
        action += (h ^ (1 << k),)
    target = Machine(k, tuple(map(readout, source.output)), (action,))

    def realize(label):
        if type(label) is not int or not 0 <= label < 1 << k:
            raise ValueError("bad label")
        x = 0
        for i in reversed(range(k)):
            if ((x & (g << i)).bit_count() ^ (label >> i)) & 1:
                x |= 1 << i
        return x

    return target, realize
