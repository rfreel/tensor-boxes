"""Finite reference implementation. No algebraic assumptions about the machine."""

from fractions import Fraction


def agreement(outputs, successors):
    """K[i,j] = 1 when no finite word can separate i from j."""
    size = len(outputs)
    if not size or len(successors) != size:
        raise ValueError("expected a nonempty total machine")
    count = len(successors[0])
    for row in successors:
        if len(row) != count or any(
            type(x) is not int or not 0 <= x < size for x in row
        ):
            raise ValueError("invalid transition table")
    # Initially mark every difference visible under the empty word.
    table = [[int(a == b) for b in outputs] for a in outputs]
    pairs = [(i, j) for i in range(size) for j in range(i) if table[i][j]]
    while True:
        remove = [
            (i, j)
            for i, j in pairs
            if table[i][j]
            and any(
                not table[x][y]
                for x, y in zip(successors[i], successors[j], strict=True)
            )
        ]
        if not remove:
            return table
        for i, j in remove:
            table[i][j] = table[j][i] = 0


def rank_q(matrix):
    """Independent exact row reduction over the rationals."""
    pivots = {}
    for values in matrix:
        if len(values) != len(matrix[0]):
            raise ValueError("ragged matrix")
        row = [Fraction(a) for a in values]
        for j in range(len(row)):
            scale = row[j]
            if not scale:
                continue
            if j not in pivots:
                pivots[j] = [x / scale for x in row]
                break
            row = [x - scale * y for x, y in zip(row, pivots[j], strict=True)]
    return len(pivots)


def measure(outputs, successors):
    matrix = agreement(outputs, successors)
    classes = rank_q(matrix)
    return classes, (classes - 1).bit_length()
