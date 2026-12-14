"""Offline checks. The source lock describes the baseline, not the correctness of edits."""

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def load(name):
    return json.loads(Path(f"provenance/{name}.json").read_text())


def verify():
    subprocess.run(["git", "fsck", "--full", "--strict"], check=True)
    records, locks = load("sources"), load("files")
    require(len(records) == 22 and len(locks) == 2547, "incomplete baseline index")
    for record in records:
        tag = record["tag"]
        require(
            git("rev-parse", tag + "^{commit}") == record["commit"], "wrong tag " + tag
        )
    for name in ["files", "sources"]:
        p = "provenance/" + name + ".json"
        require(
            Path(p).read_bytes()
            == subprocess.check_output(["git", "show", "baseline/imports:" + p]),
            "modified " + p,
        )
    tree = git("ls-tree", "-r", "--name-only", "baseline/imports").splitlines()
    require(
        set(tree)
        == set(locks)
        | {
            ".gitignore",
            ".gitattributes",
            "provenance/files.json",
            "provenance/sources.json",
        },
        "unexpected import tree",
    )
    failures = [
        p
        for p, h in locks.items()
        if Path(p).is_symlink()
        or not Path(p).is_file()
        or hashlib.sha256(Path(p).read_bytes()).hexdigest() != h
    ]
    require(not failures, f"changed/missing imported files: {failures[:6]}")
    print(
        f"PASS {len(records)} deliveries, {len(locks)} imported files, {len(set(r['tag'] for r in records))} import tags",
        flush=True,
    )


def proofs():
    exports = sorted(
        p
        for p in load("files")
        if Path(p).name in ("theorem.ndjson", "solution.ndjson")
    )
    require(len(exports) == 15, "proof export set changed")
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    for p in exports:
        require(b"sorryAx" not in Path(p).read_bytes(), "admitted export " + p)
        subprocess.run(["leanchecker", "--silent", "--from-export", p], check=True)
        print("PASS", p, flush=True)
    with tempfile.TemporaryDirectory() as d:
        f = Path(d) / "Five.lean"
        f.write_bytes(Path("descent/strategy/Five.lean").read_bytes())
        env = {**os.environ, "LEAN_PATH": d}
        subprocess.run(
            ["lean", "-o", "Five.olean", "Five.lean"], cwd=d, env=env, check=True
        )
        subprocess.run(["leanchecker", "Five"], cwd=d, env=env, check=True)
        print("PASS Five.lean build and replay")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--proofs", action="store_true")
    args = parser.parse_args()
    verify()
    if args.proofs:
        proofs()
