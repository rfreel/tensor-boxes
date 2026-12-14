"""Standalone full simulator and pair distinguishability oracle. Standard library only."""

import json
import sys
from collections import deque
from itertools import combinations, product


def flatten_tree(spec):
    # Flatten to a postorder array of sensor instructions. Raw state is a tuple
    # of option indices. No step consults equivalence labels or child machines.
    program = []
    dimensions = []

    def flatten(s):
        if "values" in s:
            args = (s, len(dimensions), None)
            dimensions.append(len(s["values"]))
        else:
            args = (s, flatten(s["left"]), flatten(s["right"]))
        program.append(args)
        return len(program) - 1

    flatten(spec)
    return dimensions, program


def tick(program, raw):
    data = []
    for s, u, v in program:
        if v is None:
            data.append(s["values"][raw[u]])
            continue
        a, b, c, d = data[u]
        e, f, g, h = data[v]
        result = [a * e + c * f, b * e + d * f, a * g + c * h, b * g + d * h]
        if s["sensor"] == "bit":
            result = [0, 1, 1, 0] if result[1] & 1 else [1, 0, 0, 1]
        if s["sensor"] == "left":
            result = data[u]
        data.append(result)

    targets = []
    for command in (0, 1):
        inputs = [None] * len(program)
        inputs[-1] = command
        after = []
        for i in reversed(range(len(program))):
            s, u, v = program[i]
            if v is None:
                after.append(s["moves"][inputs[i]][raw[u]])
            else:
                codes = s["wire"][4 * inputs[i] : 4 * inputs[i] + 4]
                route = codes[(data[u][0] & 1) * 2 + (data[v][0] & 1)]
                inputs[u] = int(route >= 2)
                inputs[v] = route & 1
        targets.append(tuple(reversed(after)))
    return data[-1], targets


def trace(request):
    _, program = flatten_tree(request["tree"])
    raw = request["initial"]
    history = []
    for a in request["actions"]:
        out, targets = tick(program, raw)
        raw = targets[a]
        history.append((out, raw))
    return history


def simulate(spec):
    dimensions, program = flatten_tree(spec)
    universe = list(product(*(range(n) for n in dimensions)))
    index = {x: i for i, x in enumerate(universe)}
    outputs = []
    edges = []
    for raw in universe:
        out, targets = tick(program, raw)
        outputs.append(out)
        edges.append([index[t] for t in targets])
    return dimensions, outputs, edges


def distinguish(outputs, edges):
    n = len(edges)
    pred = [[[] for _ in edges] for _ in (0, 1)]
    for i, row in enumerate(edges):
        for a, j in enumerate(row):
            pred[a][j].append(i)
    # Symmetric pair reachability, stored as a dense byte matrix.
    marked = bytearray(n * n)
    work = deque()
    for i, j in combinations(range(n), 2):
        if outputs[i] != outputs[j]:
            marked[i * n + j] = marked[j * n + i] = 1
            work.append((i, j))
    while work:
        x, y = work.popleft()
        for buckets in pred:
            for i in buckets[x]:
                for j in buckets[y]:
                    if not marked[i * n + j]:
                        marked[i * n + j] = marked[j * n + i] = 1
                        work.append((i, j))
    reps = []
    labels = []
    for i in range(n):
        if marked[i * n + i]:
            raise RuntimeError("self distinguished")
        for k, j in enumerate(reps):
            if not marked[i * n + j]:
                labels.append(k)
                break
        else:
            labels.append(len(reps))
            reps.append(i)
    for i, j in combinations(range(n), 2):
        if bool(marked[i * n + j]) != (labels[i] != labels[j]):
            raise RuntimeError("oracle inconsistency")
    return labels


def reference(s):
    records = {}

    def run(t, path):
        dims, outputs, edges = simulate(t)
        records[path] = (dims, outputs, edges, distinguish(outputs, edges))
        if "left" in t:
            run(t["left"], path + "L")
            run(t["right"], path + "R")

    run(s, "")
    return records


if __name__ == "__main__":
    for line in sys.stdin:
        request = json.loads(line)
        result = trace(request) if "tree" in request else reference(request)
        print(json.dumps(result, separators=(",", ":")), flush=True)
