"""Hash-linked append-only events. Cache files never authorize transitions."""

import fcntl
import hashlib
import json
import os
import re
import sys
import tempfile
from contextlib import contextmanager
from pathlib import Path

R = Path(__file__).resolve().parents[1]
L = R / "ledger"
P = L / "observations.jsonl"
S = L / "summaries"


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def ident(i):
    check(re.fullmatch("[a-z][a-z0-9_]{0,62}", i), "invalid id")
    return i


def enc(x):
    return json.dumps(
        x, ensure_ascii=True, sort_keys=True, separators=(",", ":"), allow_nan=False
    )


def sha(b):
    return hashlib.sha256(b).hexdigest()


def digest(p):
    return sha(p.read_bytes())


def atomic(p, b):
    p.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=p.parent, delete=False) as f:
        f.write(b)
        f.flush()
        os.fsync(f.fileno())
    os.replace(f.name, p)


def manifest(files, root=R):
    return "".join(f"{digest(p)}  {p.relative_to(root)}\n" for p in files).encode()


def target(i):
    d = R / "lean/challenges" / ident(i)
    files = [
        d / x for x in ("Challenge.lean", "comparator.json", "model.json", "audit.md")
    ]
    check(
        all(x.is_file() and not x.is_symlink() for x in files),
        "missing challenge files",
    )
    return d, manifest(files)


def history():
    out = []
    prev = "0" * 64
    for j, b in enumerate(P.read_bytes().splitlines(True)):
        x = json.loads(b)
        check(
            b == (enc(x) + "\n").encode() and x["prev"] == prev and x["index"] == j,
            "corrupt ledger",
        )
        prev = sha(b)
        out.append(x)
    return out


def frozen(i):
    d, m = target(i)
    check((d / "target.sha256").read_bytes() == m, "mutated challenge")
    xs = [x for x in history() if x["id"] == i]
    check(
        xs and xs[0]["kind"] == "freeze" and xs[0]["target"] == sha(m),
        "unanchored freeze",
    )
    return xs


@contextmanager
def lock():
    with P.open("rb") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        yield


def state(xs):
    return next((x["state"] for x in reversed(xs) if "state" in x), None)


def add(i, kind, stage=None, **fields):
    xs = history()
    old = state([e for e in xs if e["id"] == ident(i)])
    check(old not in ("Proved", "Refuted", "Retracted", "Escalated"), "terminal state")
    if old is None:
        check(kind == "freeze" and stage == "Open", "must freeze before logging")
    if stage:
        allowed = {
            None: ["Open"],
            "Open": ["Proposed"],
            "Proposed": ["Quarantined"],
            "Quarantined": ["Staging"],
            "Staging": ["Proved", "Refuted"],
        }
        check(
            stage in allowed.get(old, [])
            or (old and stage in ("Retracted", "Escalated")),
            "invalid transition",
        )
        fields["state"] = stage
    prev = sha((enc(xs[-1]) + "\n").encode()) if xs else "0" * 64
    row = dict(fields, index=len(xs), id=i, kind=kind, prev=prev)
    with P.open("ab") as f:
        f.write((enc(row) + "\n").encode())
        f.flush()
        os.fsync(f.fileno())
    if stage:
        with (R / "LEDGER.md").open("a") as f:
            f.write(f"| {len(xs)} | {i} | {stage} | {kind} |\n")
    cache(xs + [row], len(xs))


def freeze(i):
    d, m = target(i)
    check(not any(x["id"] == i for x in history()), "id already used")
    src = (d / "Challenge.lean").read_text()
    check(
        src.count("theorem target :") == 1
        and src.count(":= by sorry") == 1
        and src.rstrip().endswith(":= by sorry\nend Runs"),
        "expected a single terminal target",
    )
    check(
        not re.search(r"(?m)^\s*(?:public\s+)?import\b", src),
        "require self-contained statement",
    )
    cfg = json.loads((d / "comparator.json").read_text())
    check(
        cfg
        == dict(
            challenge_module="Challenge",
            solution_module="Solution",
            theorem_names=["Runs.target"],
            permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
        ),
        "unexpected comparator",
    )
    with (d / "target.sha256").open("xb") as f:
        f.write(m)
    add(i, "freeze", "Open", target=sha(m))


def summary(xs, a, b):
    chunk = xs[a:b]
    failures = [
        e
        for e in chunk
        if e["kind"]
        in [
            "counterexample",
            "control_failure",
            "grammar_failure",
            "gate_failure",
            "draft_failure",
        ]
    ]
    return dict(
        first=a,
        last=b - 1,
        end=sha((enc(chunk[-1]) + "\n").encode()),
        failures=len(failures),
        last_kind=chunk[-1]["kind"],
        example=failures[-1]["index"] if failures else None,
    )


def cache(xs, j):
    w = 1
    while (j + 1) % w == 0:
        a = j + 1 - w
        atomic(S / f"{a}-{j}.json", (enc(summary(xs, a, j + 1)) + "\n").encode())
        w *= 2
    if j == len(xs) - 1:
        # Wake never decodes the raw log. Lookup the old prefix using aligned blocks.
        recent = 4
        raw = P.read_bytes().splitlines(True)
        start = 0
        index = {}
        for n, (x, b) in enumerate(zip(xs, raw, strict=True)):
            if x["kind"] in (
                "counterexample",
                "control_failure",
                "grammar_failure",
                "draft_failure",
                "gate_failure",
            ):
                index.setdefault(x.get("grammar", "draft"), []).append(
                    [start, len(b), sha(b)]
                )
            start += len(b)
        atomic(S / "obstructions.json", (enc(index) + "\n").encode())
        atomic(
            S / "head.json",
            (enc(dict(count=len(xs), size=start, recent=xs[-recent:])) + "\n").encode(),
        )


def wake():
    if P.stat().st_size == 0:
        return []
    h = json.loads((S / "head.json").read_bytes())
    check(h["size"] == P.stat().st_size, "rebuild summaries")
    end = h["count"] - len(h["recent"])
    a = 0
    out = []
    while a < end:
        b = a + (1 << ((end - a).bit_length() - 1))
        out.append(json.loads((S / f"{a}-{b - 1}.json").read_text()))
        a = b
    return out + h["recent"]


def zoom(grammar):
    ix = json.loads((S / "obstructions.json").read_bytes())
    with P.open("rb") as f:
        for pos, size, hashed in ix.get(grammar, []):
            f.seek(pos)
            b = f.read(size)
            check(sha(b) == hashed, "rebuild obstruction index")
            yield json.loads(b)


if __name__ == "__main__":
    with lock():
        cmd, *args = sys.argv[1:]
        if cmd == "freeze":
            freeze(*args)
        elif cmd == "rebuild":
            xs = history()
            for p in S.glob("*.json"):
                p.unlink()
            for j in range(len(xs)):
                cache(xs, j)
        elif cmd == "wake":
            print(enc(wake()))
        elif cmd == "zoom":
            print(enc(list(zoom(*args))))
        elif cmd == "verify":
            for i in set(x["id"] for x in history()):
                frozen(i)
        elif cmd == "retract":
            i, reason = args
            frozen(i)
            add(i, "retraction", "Retracted", reason=reason)
        else:
            raise SystemExit("freeze ID | verify | wake | rebuild | retract ID REASON")
