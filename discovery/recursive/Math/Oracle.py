"""Independent of the proof emitter, discovery and Lean model translator."""

import json
import random
import re
from pathlib import Path

from prooftrail.model.parser import load_specification
from prooftrail.verification.engine import verify


def classify(path):
    s = load_specification(path)
    g = s.system
    names = [v.name for v in g.variables]

    def enc(x):
        vals = tuple(x[n] for n in names)
        return vals if len(vals) > 1 else vals[0]

    tasks = [
        p
        for p in s.properties
        if p.kind in ("invariant", "reachability", "deadlock_free")
    ]
    omitted = [(p.id, p.kind) for p in s.properties if p not in tasks]
    results = verify(g, tasks).results
    truth = []
    for p, t in zip(tasks, results, strict=True):
        assert p.id == t.property_id and t.status.value in ("HOLDS", "VIOLATED")
        truth.append((t.status.value == "HOLDS") != (p.kind == "reachability"))
    (x,) = g.initial_states()
    todo = [x]
    seen = {}
    while todo:
        x = todo.pop()
        if enc(x) in seen:
            continue
        dest = dict(g.successors(x))
        succ = [enc(dest.get(a.id, x)) for a in g.transitions]
        labs = []
        for p in tasks:
            if p.kind == "invariant":
                labs.append(p.holds_in(x))
            elif p.kind == "reachability":
                labs.append(not p.target.evaluate(x))
            else:
                labs.append(not p.is_violation(x, bool(dest)))
        seen[enc(x)] = (succ, labs)
        todo.extend(dest.values())
    return truth, seen, omitted


def full(seed):
    # Independent four-register simulator, no tensor multiplication.
    r = random.Random(seed)
    a, b, c, z = [r.randrange(1, 4) for _ in range(4)]
    v = r.randrange(4)
    todo = [(v, v, v, v)]
    graph = {}

    def key(x):
        i, j, k, last = x
        return ((i, j), k, last)

    while todo:
        x = todo.pop()
        if key(x) in graph:
            continue
        i, j, k, last = x
        edges = []
        for u in [0, 1]:
            p = (u + i + last) & 1
            q = (u + k + j) & 1
            us = [(p + i + j) & 1, (p + z * i) & 1, (q + k + last) & 1, (q + z * k) & 1]
            y = tuple((a * h + b * d + c) & 3 for h, d in zip(x, us, strict=True))
            todo.append(y)
            edges.append(key(y))
        graph[key(x)] = (edges, [sum(x) % 2 == 0, (i + j) % 2 == 0, i == v])
    return [all(w[1][j] for w in graph.values()) for j in range(3)], graph, []


def make(cases):
    core = Path("Core.txt").read_text()
    source = "import Inputs\nopen D\n" + core
    names = ["D." + n for n in re.findall("^theorem (\\w+)", core, re.M)]
    records = []
    for i, path in enumerate(cases):
        truth, graph, omit = full(path) if isinstance(path, int) else classify(path)
        assert truth == [
            all(v[1][j] for v in graph.values()) for j in range(len(truth))
        ]
        records.append(
            dict(
                path=path,
                truth=truth,
                excluded=omit,
                graph=[(k, *v) for k, v in graph.items()],
            )
        )
        source += f"namespace M{i}\n"
        for j, b in enumerate(truth):
            sign = "" if b else "¬ "
            source += f"theorem claim{j} : {sign}Safe g p{j} := by sorry\n"
            names.append(f"M{i}.claim{j}")
        source += f"end M{i}\n"
    Path("reference.json").write_text(json.dumps(records, indent=2))
    Path("Challenge.lean").write_text(source)
    Path("comparator.json").write_text(
        json.dumps(
            dict(
                challenge_module="Challenge",
                solution_module="Answers",
                theorem_names=names,
                definition_names=[],
                permitted_axioms=["propext", "Quot.sound", "Classical.choice"],
            ),
            indent=2,
        )
    )
