"""Only run from the trusted base. All changed paths are untrusted bytes."""

import hashlib
import json
import subprocess
import sys


def git(*args):
    return subprocess.check_output(["git", *args])


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def guard(base, head):
    changed = git("diff", "--no-renames", "--name-only", "-z", base, head, "--").split(
        b"\0"
    )
    for path in filter(None, changed):
        parts = path.lower().split(b"/")
        protected = (
            parts[0]
            in (
                b".github",
                b"tensor",
                b"harness",
                b"ledger.md",
                b".gitattributes",
                b".gitmodules",
            )
            or parts[-1] == b"agents.md"
            or path.lower().startswith(
                (
                    b"lean/proved",
                    b"lean/challenges",
                    b"lean/lean-toolchain",
                    b"lean/lake",
                    b"ledger/refutations",
                )
            )
        )
        require(not protected, f"Requires separate trusted review: {path!r}")
        obj = git("ls-tree", "-z", head, "--", b":(literal)" + path)
        require(
            not obj or obj.startswith((b"100644 blob ", b"100755 blob ")),
            "nonregular input",
        )
        if path != b"ledger/observations.jsonl":
            continue
        before = git("show", base + ":ledger/observations.jsonl")
        after = git("show", head + ":ledger/observations.jsonl")
        require(after.startswith(before), "ledger history changed")
        prev = "0" * 64
        drafts = {}
        offset = 0
        for i, row in enumerate(after.splitlines(keepends=True)):
            event = json.loads(row)
            require(
                row
                == (
                    json.dumps(
                        event, sort_keys=True, ensure_ascii=False, separators=(",", ":")
                    )
                    + "\n"
                ).encode(),
                "noncanonical ledger",
            )
            require(
                event["prev"] == prev
                and type(event["index"]) is int
                and event["index"] == i,
                "broken history",
            )
            if offset >= len(before):
                require(
                    event.get("state") not in ("Proved", "Refuted")
                    and event["kind"] not in ("promoted", "refuted"),
                    "independent review required",
                )
            if event["kind"] == "draft":
                key = event["id"]
                drafts[key] = drafts.get(key, 0) + 1
                require(event["attempt"] == drafts[key] <= 10, "draft budget")
            offset += len(row)
            prev = hashlib.sha256(row).hexdigest()


if __name__ == "__main__":
    guard(*sys.argv[1:])
