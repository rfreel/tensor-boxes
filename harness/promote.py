"""Only the reviewer-controlled checkout may publish. Never load a factory module."""

import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import stage

import ledger as db

R = db.R


def git(*args):
    return subprocess.check_output(["/usr/bin/git", "-C", R, *args]).strip()


def clean():
    db.check(
        not git("status", "--porcelain", "--untracked-files=all"),
        "require clean dedicated checkout",
    )
    return git("rev-parse", "HEAD").decode()


def request(i, head):
    return f"frame-c-v1 {head} {db.ident(i)}\n".encode()


def authorize(i, xs, head):
    reviewer = stage.author()
    db.check(
        reviewer not in {x["author"] for x in xs if x["kind"] == "draft"},
        "same drafter cannot promote",
    )
    db.check(os.getuid() != 0, "use separate unprivileged reviewer account")
    allow = Path("/etc/tensor-boxes/reviewers")
    for p in (allow.parent, allow):
        st = p.lstat()
        db.check(
            not p.is_symlink() and st.st_uid == 0 and not st.st_mode & 0o022,
            "unsafe reviewer policy",
        )
    sig = Path.home() / ".tensor-boxes" / f"{head}-{i}.sig"
    subprocess.run(
        [
            "/usr/bin/ssh-keygen",
            "-Y",
            "verify",
            "-f",
            allow,
            "-I",
            reviewer,
            "-n",
            "tensor-boxes",
            "-s",
            sig,
        ],
        input=request(i, head),
        check=True,
    )
    return reviewer, sig


def validate(i, xs):
    e = xs[-1]
    db.check(db.state(xs) == "Staging" and e["kind"] == "staged", "no staged draft")
    db.check(
        1 <= e["attempt"] == sum(r["kind"] == "draft" for r in xs) <= 10,
        "attempt budget",
    )
    db.check(e["proof"] == stage.inspect(i), "staging drift")
    d = R / "factory/candidates" / i
    # Only compare bytes. No executable, path or theorem is taken from factory.
    seals = db.manifest([d / "Generated.lean", d / "candidate.json"])
    h = next(r["synthesis"] for r in reversed(xs) if r["kind"] == "proposal")
    db.check(
        seals == (d / "synthesis.sha256").read_bytes() and db.sha(seals) == h,
        "candidate drift",
    )
    db.check(any(r["kind"] == "control_pass" for r in xs), "missing control")
    if e["mode"] == "prove":
        db.check(
            any(r["kind"] == "heldout_pass" and r["synthesis"] == h for r in xs),
            "missing heldout",
        )
        db.check(
            not any(r.get("status") == "target_suspect" for r in xs),
            "unresolved counterexample",
        )
    else:
        db.check(
            e["mode"] == "disprove"
            and any(r.get("status") == "target_suspect" for r in xs),
            "missing refutation witness",
        )
        combined = "".join(
            l
            for p in stage.files(i)
            for l in p.read_text().splitlines(True)
            if not l.startswith("import ")
        )
        db.check(
            (db.L / "refutations" / f"{i}_disprove.lean").read_text() == combined,
            "negation file differs",
        )
    return e


def run(i):
    os.chdir(R)
    with db.lock():
        xs = db.frozen(i)
        e = validate(i, xs)
        head = clean()
        from check import audit

        audit()
        db.check(
            not any(
                p.is_symlink()
                for d in ("harness", "lean", "ledger")
                for p in (R / d).rglob("*")
            ),
            "linked input",
        )
        reviewer, sig = authorize(i, xs, head)
        dest = R / "lean/proved" / i
        db.check(not dest.exists() and not dest.is_symlink(), "already published")
        with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
            tmp = Path(tmp)
            out = tmp / "evidence"
            try:
                result = subprocess.run(
                    ["bash", R / "harness/gates.sh", i, "strict", out],
                    capture_output=True,
                    timeout=1200,
                )
                if result.returncode:
                    logs = sorted(out.glob("*.log"), key=lambda f: f.stat().st_mtime_ns)
                    tail = (
                        logs[-1].read_bytes()[-360:] if logs else b""
                    ) + result.stderr[-200:]
                    raise ValueError(
                        "gate rejected "
                        + db.sha(result.stdout)
                        + " "
                        + tail.decode(errors="replace")
                    )
                db.check(
                    (out / "mode.log").read_text() == "strict\n", "invalid receipts"
                )
                db.check(
                    git("rev-parse", "HEAD").decode() == head
                    and validate(i, db.frozen(i)) == e,
                    "concurrent change",
                )
                for p in stage.files(i):
                    shutil.copyfile(p, tmp / p.name)
                shutil.copyfile(sig, out / "approval.sig")
                (out / "approval.txt").write_bytes(request(i, head))
                ax = (out / "axioms.log").read_text()
                used = sorted(re.findall(r"propext|Classical.choice|Quot.sound", ax))
                content = db.manifest(
                    sorted(p for p in tmp.rglob("*") if p.is_file()), tmp
                )
                (tmp / "contents.sha256").write_bytes(content)
            except Exception as err:
                stage.fail(i, str(err))
                raise
            # Rename within one filesystem. The authoritative event is written last.
            os.rename(tmp, dest)
            old = stage.files(i)[0].parent
            for p in stage.files(i):
                p.unlink()
            old.rmdir()
            ref = e["mode"] == "disprove"
            db.add(
                i,
                "refuted" if ref else "promoted",
                "Refuted" if ref else "Proved",
                reviewer=reviewer,
                head=head,
                axioms=used,
                checkers=6,
                contents=db.sha(content),
            )
