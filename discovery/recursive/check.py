import ast
import json
from pathlib import Path

from emit import readout


def decode(x):
    class Change(ast.NodeTransformer):
        def visit_Name(self, n):
            return ast.Constant({"true": True, "false": False}[n.id])

    return ast.literal_eval(Change().visit(ast.parse(x, mode="eval")).body)


def canonical(x):
    return json.dumps(x, sort_keys=True)


def validate(ref, logs):
    for r, row in zip(ref, logs, strict=True):
        found = {
            canonical(x): canonical((d, p))
            for x, d, p in zip(
                *[decode(row[k]) for k in ("set", "edges", "labels")], strict=True
            )
        }
        expected = {canonical(x): canonical((d, p)) for x, d, p in r["graph"]}
        if found != expected or len(found) != len(decode(row["set"])):
            raise ValueError("graph mismatch")
        if [v[0] for v in row["answers"]] != r["truth"]:
            raise ValueError("sign mismatch")
        if canonical(decode(row["set"])[0]) != canonical(r["graph"][0][0]):
            raise ValueError("initial mismatch")
        for i, (yes, w) in enumerate(row["answers"]):
            if yes:
                continue
            x = r["graph"][0][0]
            for a in decode(w):
                x = json.loads(expected[canonical(x)])[0][a]
            if json.loads(expected[canonical(x)])[1][i]:
                raise ValueError("invalid refutation")


if __name__ == "__main__":
    ref = json.loads(Path("reference.json").read_text())
    logs = readout()
    validate(ref, logs)
    for r, d in zip(ref, logs, strict=True):
        print(
            r["path"],
            len(r["graph"]),
            len(decode(d["facts"])),
            r["truth"],
            r["excluded"],
        )
    for key in ("edges", "labels", "set"):
        changed = readout()
        changed[0][key] = "[]"
        try:
            validate(ref, changed)
        except ValueError:
            print("rejected", key)
        else:
            raise ValueError("mutant escaped")
