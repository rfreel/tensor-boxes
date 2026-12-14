import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "harness"))
import ledger as db


def paths(i):
    d, _ = db.target(i)
    return d, db.R / "factory/candidates" / i


def model(i):
    m = json.loads((paths(i)[0] / "model.json").read_text())
    db.check(
        m["observable"] == "complement"
        and m["model"] in ["pulse", "delayed", "constant"],
        "unsupported observation",
    )
    return m["model"]


def seal(d):
    return db.manifest([d / "Generated.lean", d / "candidate.json"])


def candidate(i):
    xs = db.frozen(i)
    d = paths(i)[1]
    h = seal(d)
    db.check(
        h == (d / "synthesis.sha256").read_bytes()
        and db.sha(h)
        == next(x["synthesis"] for x in reversed(xs) if x["kind"] == "proposal"),
        "synthesis drift",
    )
    return json.loads((d / "candidate.json").read_text())
