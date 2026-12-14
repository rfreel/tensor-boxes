"""Run from the trusted base commit. Never import PR code."""
import subprocess
import sys

base, head = sys.argv[1:]
def git(*args):
    return subprocess.check_output(["git", *args])

changed = git("diff", "--no-renames", "--name-only", "-z", base, head, "--").split(b"\0")
for path in filter(None, changed):
    if path.split(b"/")[-1].lower() == b"agents.md" or path.startswith((
        b".github/", b"tensor/", b"harness/", b"lean/proved/", b"lean/challenges/",
        b"lean/lean-toolchain", b"lean/lake", b"ledger/refutations/", b"LEDGER.md",
    )):
        sys.exit(f"Requires separate trusted review: {path!r}")
    if path == b"ledger/observations.jsonl":
        before = git("show", base + ":ledger/observations.jsonl")
        after = git("show", head + ":ledger/observations.jsonl")
        if not after.startswith(before):
            sys.exit("ledger history changed")
        import json
        for row in after[len(before):].splitlines():
            event=json.loads(row)
            if event.get("state") in ("Proved","Refuted") or event.get("kind") in ("promoted","refuted"):
                sys.exit("publication requires independent review")
