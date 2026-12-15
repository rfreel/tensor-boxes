"""A row mask selects input bits for XOR. Bit n selects the constant one."""

from dataclasses import dataclass

Rows = tuple[int, ...]


def evaluate(rows: Rows, x: int, n: int) -> int:
    if type(x) is not int or not 0 <= x < 1 << n:
        raise ValueError("state outside cube")
    extended = x | (1 << n)
    return sum(((row & extended).bit_count() & 1) << j for j, row in enumerate(rows))


@dataclass(frozen=True)
class Machine:
    n: int
    output: Rows
    actions: tuple[Rows, ...]

    def __post_init__(self):
        if (
            type(self.n) is not int
            or self.n < 0
            or not self.output
            or type(self.actions) is not tuple
        ):
            raise ValueError("bad machine")
        for rows in (self.output, *self.actions):
            if type(rows) is not tuple or any(
                type(r) is not int or not 0 <= r < 2 << self.n for r in rows
            ):
                raise ValueError("bad row")
        if any(len(a) != self.n for a in self.actions):
            raise ValueError("bad action width")

    def read(self, x):
        return evaluate(self.output, x, self.n)

    def step(self, x, a):
        if type(a) is not int or not 0 <= a < len(self.actions):
            raise ValueError("bad command")
        return evaluate(self.actions[a], x, self.n)


@dataclass(frozen=True)
class Code:
    source_width: int
    rows: Rows
    machine: Machine
    probes: tuple[tuple[tuple[int, ...], int], ...]
    section: Rows

    def encode(self, x):
        return evaluate(self.rows, x, self.source_width)

    def realize(self, label):
        if type(label) is not int or not 0 <= label < (1 << len(self.rows)):
            raise ValueError("bad label")
        x = 0
        for i, column in enumerate(self.section):
            if label >> i & 1:
                x ^= column
        return x
