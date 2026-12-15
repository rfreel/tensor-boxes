"""Construct a quotient. The caller independently checks it in verify_code.py."""

from operator import xor

from machine import Code, Machine
from verify_code import verify, verify_box


def from_box(box, outputs, actions, *, valid=None):
    """Read bit-valued roots. Verify the entire affine interpolation for each."""
    n = box.n
    if valid is not None or box.sizes != (2,) * n:
        raise ValueError("requires an unmasked binary cube")

    def mask(node):
        if node.owner is not box.token:
            raise ValueError("foreign root")
        zero = box.at(node, (0,) * n)
        if type(zero) is not int or zero not in (0, 1):
            raise ValueError("expected binary integer output")
        candidate, row = box.const(zero), zero << n
        for i in range(n):
            if box.at(node, (0,) * i + (1,) + (0,) * (n - i - 1)) != zero:
                row |= 1 << i
                candidate = box.lift(xor, candidate, box.x[i])
        # Box hash-conses each ordered, reduced node. Identity checks every branch.
        if candidate is not node:
            raise ValueError("non-affine or nonbinary root")
        return row

    return Machine(
        n, tuple(map(mask, outputs)), tuple(tuple(map(mask, a)) for a in actions)
    )


def minimize(source: Machine) -> Code:
    n = source.n
    linear = (1 << n) - 1
    pivots, basis, probes = {}, [], []

    def reduce(row):
        coefficients = 0
        while row and (p := row.bit_length() - 1) in pivots:
            vector, combination = pivots[p]
            row ^= vector
            coefficients ^= combination
        return row, coefficients

    def retain(row, word, bit):
        row &= linear
        leftover, combination = reduce(row)
        if leftover:
            pivots[leftover.bit_length() - 1] = (
                leftover,
                combination ^ (1 << len(basis)),
            )
            basis.append(row)
            probes.append((word, bit))

    def pull(row, action):
        result = 0
        while row:
            low = row & -row
            result ^= action[low.bit_length() - 1]
            row ^= low
        return result

    for bit, row in enumerate(source.output):
        retain(row, (), bit)
    cursor = 0
    while cursor < len(basis):
        word, bit = probes[cursor]
        for a, action in enumerate(source.actions):
            # Prepending a command pulls a later observation back to the present.
            retain(pull(basis[cursor], action), (a,) + word, bit)
        cursor += 1

    k = len(basis)

    def compress(row):
        leftover, coefficients = reduce(row & linear)
        if leftover:
            raise ArithmeticError("span is not closed")
        return coefficients | ((row >> n) << k)

    output = tuple(map(compress, source.output))
    actions = tuple(
        tuple(compress(pull(row, a)) for row in basis) for a in source.actions
    )
    # Solve the triangular system for one preimage of each unit label.
    section = []
    for j in range(k):
        x = 0
        for p, (row, combination) in sorted(pivots.items()):
            if ((x & row).bit_count() ^ (combination >> j)) & 1:
                x |= 1 << p
        section.append(x)
    return Code(
        n, tuple(basis), Machine(k, output, actions), tuple(probes), tuple(section)
    )


def minimize_box(box, outputs, actions, *, valid=None):
    """Compile binary roots and verify the result against the original diagrams."""
    outputs = tuple(outputs)
    actions = tuple(tuple(a) for a in actions)
    model = from_box(box, outputs, actions, valid=valid)
    verify_box(box, outputs, actions, model, valid=valid)
    code = minimize(model)
    verify(model, code)
    return model, code
