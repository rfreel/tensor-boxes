"""Recursive deterministic tensor machines. Routes read only pre-step public tensors."""

from dataclasses import dataclass

from symbolic import Box, Result


@dataclass
class Region:
    children: tuple
    box: Box
    q: Result
    width: int
    commands: int
    context: tuple = ()
    join_table: tuple = ()

    def encode(self, raw, compact=False):
        if len(raw) != self.width:
            raise ValueError("state width")
        if not self.children:
            label = self.box.at(self.q.classifier, raw)
            return self.context[label] if compact and label >= 0 else label
        left, right = self.children
        i = left.encode(raw[: left.width], compact)
        j = right.encode(raw[left.width :], compact)
        if min(i, j) < 0:
            return -1
        if compact:
            return self.join_table[i][j]
        return self.box.at(self.q.classifier, (i, j))

    def step(self, label, command):
        if (
            type(label) != int
            or not 0 <= label < len(self.q.outputs)
            or type(command) != int
            or not 0 <= command < self.commands
        ):
            raise ValueError("invalid open state or command")
        return self.q.transitions[label][command]


def leaf(b, obs, actions, valid=None):
    actions = tuple(actions)
    q = b.solve(obs, actions, valid)
    if not q.outputs:
        raise ValueError("empty region")
    return Region((), b, q, b.n, len(actions))


def join(left, right, commands, observe, route, allow=None):
    """Observe(l,r) and route(a,l,r) are pure. Routes return two integer commands."""
    if type(commands) != int or commands < 0:
        raise ValueError("invalid alphabet")
    kids = (left, right)
    b = Box([len(k.q.outputs) for k in kids])
    l, r = (b.row(i, k.q.outputs) for i, k in enumerate(kids))
    valid = None if allow is None else b.lift(allow, l, r)
    obs = b.lift(observe, l, r)
    actions = []

    def apply(k, t, c):
        return b.lift(k.step, t, c)

    for a in range(commands):

        def dispatch(x, y, a=a):
            pair = route(a, x, y)
            if (
                type(pair) != tuple
                or len(pair) != 2
                or any(
                    type(c) != int or not 0 <= c < k.commands
                    for c, k in zip(pair, kids)
                )
            ):
                raise ValueError("invalid route")
            return pair

        targets = b.lift(dispatch, l, r)
        actions.append(
            (
                apply(left, b.x[0], b.lift(lambda p: p[0], targets)),
                apply(right, b.x[1], b.lift(lambda p: p[1], targets)),
            )
        )
    result = leaf(b, obs, actions, valid)
    result.children = kids
    result.width = left.width + right.width
    return result


def contextualize(root):
    """Minimize contributions to root initialization in every fixed exterior.
    -1 marks invalid full states. Context labels are not open machine states."""
    seen = set()

    def visit(k, labels):
        if id(k) in seen:
            raise ValueError("use separate region instances for distinct positions")
        seen.add(id(k))
        k.context = labels
        if not k.children:
            return
        left, right = k.children

        def cell(i, j):
            v = k.box.at(k.q.classifier, (i, j))
            return labels[v] if v >= 0 else -1

        m = tuple(
            tuple(cell(i, j) for j in range(len(right.q.outputs)))
            for i in range(len(left.q.outputs))
        )

        def classes(signatures):
            ids = {}
            return tuple(
                -1 if all(x == -1 for x in v) else ids.setdefault(v, len(ids))
                for v in signatures
            ), tuple(ids)

        ls, rows = classes(m)
        rs, _ = classes(zip(*m))
        reps = [rs.index(i) for i in range(max(rs) + 1)]
        k.join_table = tuple(tuple(row[j] for j in reps) for row in rows)
        visit(left, ls)
        visit(right, rs)

    # A child class never extendible to a valid root must propagate invalidity.
    visit(root, tuple(range(len(root.q.outputs))))
    return root
