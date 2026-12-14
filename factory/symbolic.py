"""Reduced ordered multi-valued decision diagrams. No configuration iterator."""

from dataclasses import dataclass
from functools import cache

from zwicky import Tensor


@dataclass(frozen=True, eq=False)
class Node:
    owner: object
    level: int
    edges: tuple
    value: object = None


class Box:
    def __init__(self, sizes, limit=500000):
        self.sizes = tuple(sizes)
        if not self.sizes or any(type(k) != int or k < 1 for k in self.sizes):
            raise ValueError("invalid domain")
        self.n = len(self.sizes)
        self.token = object()
        self.unique = {}
        self.limit = limit
        self.x = tuple(self.row(i, range(k)) for i, k in enumerate(self.sizes))

    def intern(self, key, *args):
        if key not in self.unique:
            if len(self.unique) >= self.limit:
                raise MemoryError("node budget exceeded, quotient unknown")
            self.unique[key] = Node(self.token, *args)
        return self.unique[key]

    def const(self, v):
        return self.intern((None, type(v), v), self.n, (), v)

    def branch(self, i, children):
        c = tuple(children)
        if (
            any(x.owner is not self.token for x in c)
            or len(c) != self.sizes[i]
            or min(x.level for x in c) <= i
        ):
            raise ValueError("unordered or incomplete branch")
        return c[0] if all(x is c[0] for x in c) else self.intern((i, c), i, c)

    def row(self, i, values):
        return self.branch(i, (self.const(v) for v in values))

    def lift(self, f, *roots):
        """Pointwise pure operation over distinct aligned subgraphs."""

        if any(t.owner is not self.token for t in roots):
            raise ValueError("foreign diagram")

        @cache
        def visit(*args):
            i = min(t.level for t in args)
            if i == self.n:
                return self.const(f(*(t.value for t in args)))
            return self.branch(
                i,
                (
                    visit(*(t.edges[j] if t.level == i else t for t in args))
                    for j in range(self.sizes[i])
                ),
            )

        return visit(*roots)

    def tensors(self, rows, combine):
        """One typed tensor per option. Left fold with a binary assembly rule."""
        if len(rows) != self.n:
            raise ValueError("row count")
        acc = None
        for i, r in enumerate(rows):
            if (
                not all(isinstance(t, Tensor) for t in r)
                or len({t.ports for t in r}) != 1
            ):
                raise ValueError("row signature")
            t = self.row(i, r)
            acc = t if i == 0 else self.lift(combine, acc, t)
            if len({a.ports for a in leaves(acc)}) != 1:
                raise ValueError("assembly signature")
        return acc

    def substitute(self, root, action):
        """Simultaneous functional composition, with lazy multiplexer."""

        @cache
        def mux(sel, options):
            if not sel.edges:
                return options[sel.value]
            if all(t is options[0] for t in options):
                return options[0]
            i = min(sel.level, *(t.level for t in options))

            def child(t, j):
                return t.edges[j] if t.level == i else t

            return self.branch(
                i,
                (
                    mux(child(sel, j), tuple(child(t, j) for t in options))
                    for j in range(self.sizes[i])
                ),
            )

        @cache
        def visit(t):
            return mux(action[t.level], tuple(map(visit, t.edges))) if t.edges else t

        return visit(root)

    def at(self, t, key):
        if len(key) != self.n or any(
            type(j) != int or not 0 <= j < k for j, k in zip(key, self.sizes)
        ):
            raise ValueError("bad key")
        while t.edges:
            t = t.edges[key[t.level]]
        return t.value

    def solve(self, obs, actions=(), valid=None):
        """Use roots from this manager only. All actions are total, with invariant domain."""
        valid = self.const(True) if valid is None else valid
        actions = tuple(tuple(a) for a in actions)
        for root in (obs, valid, *(t for a in actions for t in a)):
            if root.owner is not self.token:
                raise ValueError("foreign diagram")
        if any(type(v) != bool for v in leaves(valid)):
            raise ValueError("nonboolean mask")
        for a in actions:
            if len(a) != self.n or any(
                any(type(j) != int or not 0 <= j < k for j in leaves(t))
                for k, t in zip(self.sizes, a)
            ):
                raise ValueError("action range")
            if False in leaves(
                self.lift(lambda v, w: not v or w, valid, self.substitute(valid, a))
            ):
                raise ValueError("action exits domain")

        def partition(*roots):
            table = {}

            def label(ok, *sig):
                if not ok:
                    return -1
                return table.setdefault(sig, len(table))

            return self.lift(label, valid, *roots), table

        p, initial = partition(obs)
        outputs = [s[0] for s in initial]
        history = [len(initial)]
        while True:
            q, signatures = partition(p, *(self.substitute(p, a) for a in actions))
            if q is p:
                return Result(
                    p, tuple(outputs), tuple(s[1:] for s in signatures), tuple(history)
                )
            if len(signatures) <= history[-1]:
                raise RuntimeError("noncanonical refinement")
            outputs = [outputs[s[0]] for s in signatures]
            history.append(len(outputs))
            p = q


@dataclass(frozen=True)
class Result:
    classifier: Node
    outputs: tuple
    transitions: tuple
    history: tuple


def nodes(t):
    seen = set()
    todo = [t]
    while todo:
        a = todo.pop()
        if a not in seen:
            seen.add(a)
            todo.extend(a.edges)
    return seen


def leaves(t):
    return [a.value for a in nodes(t) if not a.edges]


class QuotientBackend:
    finite = staticmethod(Box.solve)

    @staticmethod
    def linear(observations, actions):
        """Least invariant rational row space. Its kernel identifies equivalent inputs."""
        from fractions import Fraction

        def row(v):
            if any(type(z) not in (int, Fraction) for z in v):
                raise ValueError("exact coordinates required")
            return tuple(map(Fraction, v))

        q = list(map(row, observations))
        n = len(q[0])
        A = [list(map(row, a)) for a in actions]
        if (
            not n
            or any(len(v) != n for v in q)
            or any(len(a) != n or any(len(r) != n for r in a) for a in A)
        ):
            raise ValueError("shape")
        basis = {}
        while q:
            v = q.pop()
            for p in sorted(basis):
                v = tuple(x - v[p] * y for x, y in zip(v, basis[p]))
            if not any(v):
                continue
            p = next(i for i, x in enumerate(v) if x)
            v = tuple(x / v[p] for x in v)
            basis[p] = v
            for a in A:
                q.append(tuple(sum(x * y for x, y in zip(v, col)) for col in zip(*a)))
        return tuple(basis[p] for p in sorted(basis))
