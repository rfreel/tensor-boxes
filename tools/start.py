"""Copy a baseline project to a new, editable, uncommitted work directory."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil

root = Path(__file__).resolve().parents[1]
sources = json.loads((root / "provenance/sources.json").read_text())
packages = {
    s["folder"]: s["tag"] for s in sources if not s["folder"].startswith("provenance/")
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("package", choices=sorted(packages))
parser.add_argument("name")
args = parser.parse_args()
if not re.fullmatch("[a-z][a-z0-9-]{0,63}", args.name):
    parser.error("use lowercase words joined by hyphens")
dest = root / "work" / args.name
if dest.exists() or dest.is_symlink() or dest.parent.is_symlink():
    parser.error("destination exists or is a symlink")
locks = json.loads((root / "provenance/files.json").read_text())
items = []
for rel, digest in locks.items():
    path = Path(rel)
    if path.is_relative_to(args.package):
        src = root / path
        if (
            src.is_symlink()
            or not src.resolve().is_relative_to(root)
            or hashlib.sha256(src.read_bytes()).hexdigest() != digest
        ):
            parser.error("baseline drift in " + rel)
        items.append((src, path.relative_to(args.package)))
if not items:
    parser.error("no tracked files")
dest.mkdir(parents=True)
for src, rel in items:
    out = dest / rel
    out.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, out)
(dest / "ORIGIN.md").write_text(
    f"# {args.name}\n\nCopied from `{args.package}` at `{packages[args.package]}`.\nAll copied proof logs and exports belong to the baseline. Rebuild before claiming new results.\n"
)
print(f"Copied {len(items)} files into {dest.relative_to(root)}. No commit made.")
