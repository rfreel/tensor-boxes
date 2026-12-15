"""Check the original diagrams and all algebraic identities without the solver."""

from functools import cache

from machine import Code, Machine


def require(ok, why):
    if not ok:
        raise ValueError(why)


def index(x, size):
    return type(x) is int and 0 <= x < size


def validate_machine(model):
    require(type(model) is Machine, "machine type")
    # Revalidate widths even for data constructed without __init__.
    Machine(model.n, model.output, model.actions)


def verify_box(box, outputs, actions, source, *, valid=None):
    """Check all paths directly. Skipped decision variables must have zero weight."""
    validate_machine(source)
    n = box.n
    require(valid is None and box.sizes == (2,) * n and n == source.n, "wrong domain")
    require(len(actions) == len(source.actions), "command count")

    @cache
    def visit(node, row):
        require(node.owner is box.token, "owner")
        if not node.edges:
            require(
                index(node.value, 2) and row == node.value << n,
                "wrong leaf or skipped bit",
            )
            return
        i = node.level
        require(
            index(i, n) and len(node.edges) == 2 and not row & ((1 << i) - 1), "branch"
        )
        rest = row & ~(1 << i)
        visit(node.edges[0], rest)
        visit(node.edges[1], rest ^ (((row >> i) & 1) << n))

    for roots, rows in zip(
        (outputs, *actions), (source.output, *source.actions), strict=True
    ):
        for root, row in zip(roots, rows, strict=True):
            visit(root, row)


def verify(source, code):
    """Check affine identities in parallel on zero and every coordinate vector."""
    require(
        type(source) is Machine
        and type(code) is Code
        and type(code.machine) is Machine,
        "types",
    )
    target = code.machine
    validate_machine(source)
    validate_machine(target)
    n, k = source.n, target.n
    require(
        index(code.source_width, n + 1) and code.source_width == n and k <= n, "width"
    )
    require(len(source.actions) == len(target.actions), "command count")
    require(len(source.output) == len(target.output), "output arity")
    for columns in (code.rows, code.section, code.probes):
        require(type(columns) is tuple and len(columns) == k, "certificate length")
    require(
        all(index(x, 1 << n) for x in code.rows + code.section),
        "nonlinear encoder or bad preimage",
    )

    # One integer per state coordinate, one bit per test input.
    def apply(rows, signals, ones):
        args = (*signals, ones)
        result = []
        for mask in rows:
            value = 0
            for j, s in enumerate(args):
                if (mask >> j) & 1:
                    value ^= s
            result.append(value)
        return tuple(result)

    ones = (1 << (n + 1)) - 1
    units = tuple(1 << j for j in range(n))
    labels = apply(code.rows, units, ones)
    require(
        apply(source.output, units, ones) == apply(target.output, labels, ones),
        "readout",
    )
    for raw, small in zip(source.actions, target.actions, strict=True):
        require(
            apply(code.rows, apply(raw, units, ones), ones)
            == apply(small, labels, ones),
            "step",
        )
    columns = tuple(
        sum(((x >> j) & 1) << i for i, x in enumerate(code.section)) for j in range(n)
    )
    require(apply(code.rows, columns, 0) == units[:k], "right inverse")

    # Reconstruct each actual future observation in forward time. Remove its
    # value on the zero input, since additive constants cancel in differences.
    seen = {(): units}
    for j, probe in enumerate(code.probes):
        require(type(probe) is tuple and len(probe) == 2, "probe")
        word, bit = probe
        require(
            type(word) is tuple and len(word) <= n and index(bit, len(source.output)),
            "probe shape",
        )
        prefix = ()
        for a in word:
            require(index(a, len(source.actions)), "probe action")
            child = prefix + (a,)
            if child not in seen:
                seen[child] = apply(source.actions[a], seen[prefix], ones)
            prefix = child
        (reading,) = apply((source.output[bit],), seen[prefix], ones)
        require((reading ^ (ones if reading >> n else 0)) == labels[j], "probe value")
    return k
