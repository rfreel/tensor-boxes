import shutil
import sys
from pathlib import Path

from stage import files, inspect

import ledger as db


def prepare(i, out):
    xs = db.frozen(i)
    inspect(i)
    src, _ = db.target(i)
    for p in files(i):
        shutil.copyfile(p, out / p.name)
    for f in ("lean-toolchain", "lake-manifest.json"):
        shutil.copyfile(db.R / "lean" / f, out / f)
    shutil.copyfile(src / "comparator.json", out / "comparator.json")
    statement = (src / "Challenge.lean").read_text()
    if next(x for x in reversed(xs) if x["kind"] == "draft")["mode"] == "disprove":
        defs, goal = statement.split("theorem target :", 1)
        claim, tail = goal.split(":= by sorry")
        statement = (
            defs + "theorem target : ¬ (" + claim.strip() + ") := by sorry" + tail
        )
    p = out / "Challenge.lean"
    p.write_text(statement)
    p.chmod(0o444)
    opts = (
        (db.R / "lean/lakefile.toml")
        .read_text()
        .split("[[lean_lib]]")[0]
        .replace('["Lib"]', '["Solution"]')
    )
    (out / "lakefile.toml").write_text(
        opts
        + "".join(
            f'\n[[lean_lib]]\nname = "{m}"\n'
            for m in ("Algebra", "Seed", "Lift", "Solution", "Challenge")
        )
    )


if __name__ == "__main__":
    prepare(sys.argv[1], Path(sys.argv[2]))
