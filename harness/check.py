"""Read-only validation. For CI, compare against an externally pinned Git base."""

import re
import subprocess
import sys

from promote import validate

import ledger as db


def audit(base=None):
    xs = db.history()
    if base:
        db.check(re.fullmatch("[0-9a-f]{40}", base), "need full base commit")

        def old(*args):
            return subprocess.check_output(["git", "-C", db.R, *args])

        for name in ("ledger/observations.jsonl", "LEDGER.md"):
            if old("ls-tree", base, "--", name):
                db.check(
                    (db.R / name)
                    .read_bytes()
                    .startswith(old("show", base + ":" + name)),
                    "history truncation or edit",
                )
        for name in (
            old(
                "ls-tree",
                "-r",
                "--name-only",
                base,
                "--",
                "lean/challenges",
                "lean/proved",
                "ledger/refutations",
            )
            .decode()
            .splitlines()
        ):
            db.check(
                (db.R / name).read_bytes() == old("show", base + ":" + name),
                "frozen file changed: " + name,
            )
    actual = [
        l
        for l in (db.R / "LEDGER.md").read_text().splitlines()
        if re.match(r"^\| [0-9]+ ", l)
    ]
    expected = [
        f"| {x['index']} | {x['id']} | {x['state']} | {x['kind']} |"
        for x in xs
        if "state" in x
    ]
    db.check(actual == expected, "ledger view drift")
    for i in sorted({e["id"] for e in xs}):
        ys = db.frozen(i)
        path = [e["state"] for e in ys if "state" in e]
        legal = ["Open", "Proposed", "Quarantined", "Staging"]
        end = path[-1]
        if end in ("Retracted", "Escalated"):
            path.pop()
        elif end in ("Proved", "Refuted"):
            db.check(
                len(path) == 5
                and ys[-1]["kind"] == ("promoted" if end == "Proved" else "refuted"),
                "unsigned transition",
            )
            path.pop()
            dest = db.R / "lean/proved" / i
            receipt = dest / "contents.sha256"
            db.check(
                receipt.read_bytes()
                == db.manifest(
                    sorted(p for p in dest.rglob("*") if p.is_file() and p != receipt),
                    dest,
                )
                and db.digest(receipt) == ys[-1]["contents"],
                "publication drift",
            )
            ev = dest / "evidence"
            db.check(
                (ev / "mode.log").read_text() == "strict\n" and ys[-1]["checkers"] == 6,
                "diagnostic receipt",
            )
            db.check(
                ys[-1]["reviewer"] not in [x.get("author") for x in ys], "same author"
            )
            from promote import request

            subprocess.run(
                [
                    "/usr/bin/ssh-keygen",
                    "-Y",
                    "verify",
                    "-f",
                    "/etc/tensor-boxes/reviewers",
                    "-I",
                    ys[-1]["reviewer"],
                    "-n",
                    "tensor-boxes",
                    "-s",
                    ev / "approval.sig",
                ],
                input=request(i, ys[-1]["head"]),
                check=True,
            )
        db.check(path == legal[: len(path)] and len(path) <= 4, "skipped stage")
        db.check(sum(x["kind"] == "draft" for x in ys) <= 10, "overspent")
        if end == "Staging" and ys[-1]["kind"] == "staged":
            validate(i, ys)
        print(i, end)
    db.check(
        {p.name for p in (db.R / "lean/proved").iterdir() if p.name != ".gitkeep"}
        == {e["id"] for e in xs if e.get("state") in ("Proved", "Refuted")},
        "unregistered publication",
    )
    print("verified", len(xs), "events")


if __name__ == "__main__":
    audit(*sys.argv[1:])
