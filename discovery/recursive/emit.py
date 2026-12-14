"""Only the solver transcript and public input metadata are used here."""

import ast
import json
from pathlib import Path


def readout():
    out = []
    for line in Path("run.log").read_text().splitlines():
        if "|" not in line:
            continue
        k, v = line.split("|", 1)
        if k == "set":
            out.append(dict(answers=[]))
        if k in ("yes", "no"):
            out[-1]["answers"].append((k == "yes", v))
        elif k in ("set", "cap", "edges", "facts", "labels"):
            out[-1][k] = v
    return out


def paths(r):
    # Lean's pretty-printer renders nested products as right-associated tuples.
    # Decode only outer values and equality keys here. Never execute the log.
    def decode(v):
        class Boolean(ast.NodeTransformer):
            def visit_Name(self, n):
                return ast.Constant({"true": True, "false": False}[n.id])

        return ast.literal_eval(Boolean().visit(ast.parse(v, mode="eval")).body)

    states, edges = map(decode, [r["set"], r["edges"]])
    words = {states[0]: []}
    for _ in states:
        for x, row in zip(states, edges, strict=True):
            if x in words:
                for a, y in enumerate(row):
                    words.setdefault(y, words[x] + [a])
        if len(words) == len(states):
            break
    return [words[x] for x in states]


def emit():
    sol = "import Engine\nimport Inputs\nopen D\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    for i, (item, r) in enumerate(
        zip(json.loads(Path("map.json").read_text()), readout(), strict=True)
    ):
        name = f"M{i}"
        sol += f"namespace {name}\ndef rows : List St := {r['set']}\n"
        sol += "theorem sealedRows : cert g rows = true := by decide +kernel\n"
        sol += f"theorem exactRows : ∀ x, x ∈ rows ↔ Reach g x := exactCertificate g rows {paths(r)} sealedRows (by decide +kernel)\n"
        sol += (
            "def learned (s : St) := ("
            + r["facts"]
            + " : List Nat).all (fun i => (atoms[i]?.getD (fun _ => false)) s)\n"
        )
        sol += "theorem auxiliary : Safe g learned := certified g learned rows sealedRows (by decide +kernel)\n"
        if len(r["answers"]) != len(item["claims"]):
            raise ValueError("incomplete")
        for j, (yes, w) in enumerate(r["answers"]):
            sign = "" if yes else "¬ "
            proof = (
                f"certified g p{j} rows sealedRows" if yes else f"witness g p{j} {w}"
            )
            sol += (
                f"theorem claim{j} : {sign}Safe g p{j} := {proof} (by decide +kernel)\n"
            )
        sol += f"end {name}\n"
    Path("Answers.lean").write_text(sol)


if __name__ == "__main__":
    emit()
