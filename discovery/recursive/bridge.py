"""Fixed input compiler. No property labels or descriptions enter the solver."""

import ast
import itertools
import json
import random
from pathlib import Path

from prooftrail.model.parser import load_specification


def call(xs, op):
    return "(" + op.join(xs) + ")"


def pack(xs):
    return "(" + ", ".join(xs) + ")" if len(xs) > 1 else xs[0]


def access(i, n):
    return "s" + ".2" * i + (".1" if i + 1 < n else "")


def lit(x):
    if type(x) is bool:
        return str(x).lower()
    if type(x) is int:
        return f"({x} : Int)"
    if type(x) is str:
        return json.dumps(x, ensure_ascii=False)
    raise ValueError(x)


def translate(e, env):
    def tr(x):
        if isinstance(x, ast.Constant):
            return lit(x.value)
        if isinstance(x, ast.Name):
            if x.id in ("True", "true", "False", "false"):
                return x.id.lower()
            return env[x.id]
        if isinstance(x, ast.UnaryOp):
            return (
                "("
                + {ast.Not: "!", ast.USub: "-", ast.UAdd: ""}[type(x.op)]
                + tr(x.operand)
                + ")"
            )
        if isinstance(x, ast.BoolOp):
            return call(
                [tr(t) for t in x.values], {ast.And: " && ", ast.Or: " || "}[type(x.op)]
            )
        if isinstance(x, ast.BinOp):
            op = {ast.Add: " + ", ast.Sub: " - ", ast.Mult: " * "}[type(x.op)]
            return call([tr(x.left), tr(x.right)], op)
        if isinstance(x, ast.IfExp):
            return f"(if {tr(x.test)} then {tr(x.body)} else {tr(x.orelse)})"
        if isinstance(x, ast.Compare):
            a = tr(x.left)
            ps = []
            for op, b in zip(x.ops, x.comparators, strict=True):
                if isinstance(op, ast.In | ast.NotIn):
                    pred = call(
                        [f"({a} == {tr(v)})" for v in b.elts] + ["false"], " || "
                    )
                    ps.append(("!" if isinstance(op, ast.NotIn) else "") + pred)
                    continue
                sym = {
                    ast.Eq: "=",
                    ast.NotEq: "≠",
                    ast.Lt: "<",
                    ast.LtE: "≤",
                    ast.Gt: ">",
                    ast.GtE: "≥",
                }[type(op)]
                ps.append(f"(decide ({a} {sym} {tr(b)}))")
                a = tr(b)
            return call(ps, " && ")
        raise ValueError(ast.dump(x))

    return tr(ast.parse(e.source, mode="eval").body)


def predicates(s):
    return [
        p
        for p in s.properties
        if p.kind in ("invariant", "reachability", "deadlock_free")
    ]


def public(path):
    s = load_specification(path)
    g = s.system
    vs = g.variables
    (start,) = g.initial_states()
    names = [v.name for v in vs]
    env = {k: access(i, len(vs)) for i, k in enumerate(names)}
    tp = " × ".join(
        {"integer": "Int", "enum": "String", "boolean": "Bool"}[v.kind] for v in vs
    )
    init = pack([lit(start[k]) for k in names])
    guards = [translate(a.guard, env) for a in g.transitions]
    lines = []
    for i, a in enumerate(g.transitions):
        upd = env | {k: translate(e, env) for k, e in a.updates}
        lines.append(
            f"  | {i} => if {guards[i]} then {pack([upd[k] for k in names])} else s"
        )
    lines.append("  | _ => s")
    ops = list(range(len(guards)))
    body = (
        f"abbrev St := {tp}\ndef step (s : St) (a : Nat) : St := match a with\n"
        + "\n".join(lines)
    )
    body += f"\ndef g : Sys St := ⟨{init}, {ops}, step⟩\ndef fuel := 4096\n"
    props = []
    for p in predicates(s):
        if p.kind == "invariant":
            val = translate(p.expression, env)
        elif p.kind == "reachability":
            val = "!" + translate(p.target, env)
        else:
            val = call(
                guards + [translate(p.unless, env) if p.unless else "false"], " || "
            )
        props.append((p.id, p.kind, val))
    features = list(
        dict.fromkeys(guards + [f"({env[k]} == {lit(start[k])})" for k in names])
    )
    return body, props, features


def tensor(seed):
    r = random.Random(seed)
    a, b, c, z = [r.randrange(1, 4) for _ in range(4)]
    init = r.randrange(4)
    body = f"""abbrev St := (Nat × Nat) × (Nat × Nat)
def l : Sys Nat := ⟨{init}, [0,1], fun s u => ({a}*s+{b}*u+{c})%4⟩
def f (x y u : Nat) := ((u+x+y)%2,(u+{z}*x)%2)
def h := fork l l [0,1] f
def g := fork h h [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def pl := Plan.leaf l 4
def ph := Plan.pair pl pl [0,1] f
def tree : Plan St g := Plan.pair ph ph [0,1] (fun x y u => ((u+x.1+y.2)%2,(u+y.1+x.2)%2))
def fuel := budget tree
def out (x : Nat × Nat) := Z.times (Z.mat (x.1%2 == 1)) (Z.mat (x.2%2 == 1))
"""
    props = [
        ("matrix", "invariant", "((Z.times (out s.1) (out s.2)).a == 1)"),
        ("local", "invariant", "((out s.1).a == 1)"),
        ("frozen", "invariant", "(s.1.1 == " + str(init) + ")"),
    ]
    return (
        body,
        props,
        [
            f"(s.{x}.{y} == {v})"
            for x, y in [(1, 1), (1, 2), (2, 1), (2, 2)]
            for v in range(4)
        ],
    )


def generate(cases):
    source = "import Model\nimport TensorSpec\nopen D\n"
    runs = "import Inputs\nimport Probe\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    metadata = []
    for i, path in enumerate(cases):
        name = f"M{i}"
        body, props, fs = tensor(path) if isinstance(path, int) else public(path)
        assert props
        atoms = [f"(!({a}) || !({b}))" for a, b in itertools.combinations(fs, 2)]
        source += f"namespace {name}\n" + body
        for j, (_, _, p) in enumerate(props):
            source += f"def p{j} (s : St) : Bool := {p}\n"
        source += (
            "def atoms : List (St → Bool) := [\n"
            + ",\n".join("  fun s => " + a for a in atoms)
            + "]\n"
        )
        source += f"end {name}\n"
        ps = ", ".join(f"{name}.p{j}" for j in range(len(props)))
        runs += f"#eval D.probe {name}.g {name}.fuel [{ps}] {name}.atoms\n"
        metadata.append(dict(input=path, claims=[v[:2] for v in props], atoms=atoms))
    Path("Inputs.lean").write_text(source)
    Path("Execute.lean").write_text(runs)
    Path("map.json").write_text(json.dumps(metadata, indent=2))
