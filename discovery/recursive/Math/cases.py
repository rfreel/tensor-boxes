import json
import random
import sys
from pathlib import Path


def suite():
    groups = ["peterson", "producer_consumer", "resource_protocol", "traffic_light"]
    files = [
        str(p)
        for group in groups
        for p in sorted((Path("examples") / group).glob("*.yaml"))
    ]
    if len(files) != 7:
        raise ValueError(files)
    draw = random.Random(int(Path("seed.txt").read_text()))
    return files + draw.sample(range(1 << 30), 4)


if __name__ == "__main__":
    cases = suite()
    if sys.argv[1] == "input":
        from bridge import generate

        generate(cases)
    elif sys.argv[1] == "challenge":
        from Oracle import make

        make(cases)
    elif sys.argv[1] == "audit":
        names = json.loads(Path("comparator.json").read_text())["theorem_names"]
        for i in range(len(cases)):
            names.extend(f"M{i}.{n}" for n in ("auxiliary", "exactRows"))
        Path("Audit.lean").write_text(
            "import Answers\n" + "".join(f"#print axioms {n}\n" for n in names)
        )
