import os
import pwd
import re
import sys

import ledger as db

R = db.R


def files(i):
    d = R / "lean/staging" / db.ident(i)
    return [d / (m + ".lean") for m in ("Algebra", "Seed", "Lift", "Solution")]


def author():
    return pwd.getpwuid(os.getuid()).pw_name


def admit(i):
    xs = db.frozen(i)
    db.check(
        db.state(xs) in ["Proposed", "Quarantined", "Staging"], "invalid lifecycle"
    )
    mode = (
        "disprove" if any(x.get("status") == "target_suspect" for x in xs) else "prove"
    )
    if db.state(xs) == "Proposed":
        db.check(
            mode == "disprove" and xs[-1]["kind"] == "control_pass", "not quarantined"
        )
        db.add(i, "refutation_requested", "Quarantined")
    return mode


def begin(i):
    mode = admit(i)
    xs = db.frozen(i)
    db.check(
        xs[-1]["kind"]
        in ["heldout_pass", "refutation_requested", "draft_failure", "gate_failure"],
        "pending draft or review",
    )
    n = sum(e["kind"] == "draft" for e in xs) + 1
    db.check(n <= 10, "review required")
    db.add(i, "draft", attempt=n, author=author(), mode=mode)
    files(i)[0].parent.mkdir(parents=True, exist_ok=True)


def fail(i, why):
    xs = db.frozen(i)
    db.check(xs[-1]["kind"] in ["draft", "staged"], "no open attempt")
    n = xs[-1]["attempt"]
    db.add(
        i,
        "draft_failure" if xs[-1]["kind"] == "draft" else "gate_failure",
        attempt=n,
        obstruction=why[:600],
    )
    if n >= 10:
        reasons = [e["obstruction"] for e in db.frozen(i) if "obstruction" in e]
        db.add(
            i,
            "budget_exhausted",
            "Escalated",
            obstruction=min(reasons, key=len),
            action="human_review",
        )


def inspect(i):
    ps = files(i)
    db.check(
        not ps[0].parent.is_symlink() and set(ps[0].parent.iterdir()) == set(ps),
        "unexpected staging contents",
    )
    db.check(
        all(p.is_file() and not p.is_symlink() for p in ps), "missing or linked proof"
    )
    for p, imp in zip(ps, ["", "Algebra", "Seed", "Lift"]):
        s = p.read_text()
        db.check(
            not re.search(
                r"(?i)sorry|native_decide|ofreduce|python|\b(axiom|unsafe|extern|syntax|macro|elab|initialize|run_cmd|set_option|opaque|partial|attribute)\b|#|@\[",
                s,
            ),
            "prohibited tokens in " + p.name,
        )
        db.check(
            [l for l in s.splitlines() if "import" in l]
            == (["import " + imp] if imp else []),
            "bad imports",
        )
        db.check(
            s.isascii()
            or not any(ord(c) > 127 and c not in "∀∃→↔≤≥≠∧∨¬↑↓⟨⟩∣ℕλ·×⇒∈⊢" for c in s),
            "unexpected unicode",
        )
    d, _ = db.target(i)
    prefix, stmt = (d / "Challenge.lean").read_text().split("theorem target :", 1)
    db.check(
        ps[0].read_text().strip() == prefix.strip() + "\nend Runs", "changed model"
    )
    return db.sha(db.manifest(ps))


def finish(i):
    xs = db.frozen(i)
    e = xs[-1]
    db.check(e["kind"] == "draft" and e["author"] == author(), "no matching draft")
    try:
        h = inspect(i)
    except Exception as err:
        fail(i, str(err))
        raise
    db.add(
        i,
        "staged",
        "Staging" if db.state(xs) == "Quarantined" else None,
        attempt=e["attempt"],
        author=e["author"],
        mode=e["mode"],
        proof=h,
    )


if __name__ == "__main__":
    with db.lock():
        op, i, *args = sys.argv[1:]
        {"begin": begin, "finish": finish, "fail": fail}[op](i, *args)
