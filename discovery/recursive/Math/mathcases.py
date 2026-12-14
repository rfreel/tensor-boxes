import json
import sys
from pathlib import Path

from bridge import generate
from Oracle import make

cases = [f"input{i}.json" for i in range(6)]
if sys.argv[1] == "input":
    generate(cases)
elif sys.argv[1] == "challenge":
    make(cases)
elif sys.argv[1] == "audit":
    names = json.loads(Path("comparator.json").read_text())["theorem_names"]
    for i in range(len(cases)):
        names.extend(f"M{i}.{n}" for n in ("auxiliary", "exactRows"))
    Path("Audit.lean").write_text(
        "import Answers\n" + "".join(f"#print axioms {n}\n" for n in names)
    )
