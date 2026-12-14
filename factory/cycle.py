"""Advance open targets with adapters. Never draft or publish."""

import sys

import propose
import quarantine
from common import db


def cycle(i):
    for _ in range(10):
        xs = db.frozen(i)
        if db.state(xs) not in ("Open", "Proposed"):
            return db.state(xs)
        if any(x.get("status") == "target_suspect" for x in xs):
            return "needs Lean negation review"
        if xs[-1]["kind"] != "proposal":
            propose.run(i)
        if quarantine.run(i):
            return "Quarantined"
    return "search stopped"


if __name__ == "__main__":
    for i in sys.argv[1:] or sorted({x["id"] for x in db.history()}):
        print(i, cycle(i))
