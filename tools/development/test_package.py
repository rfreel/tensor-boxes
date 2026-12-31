"""Run against a downloaded frozen CI artifact and its local Git merge object."""
import argparse
import io
import json
from pathlib import Path
import sys
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import package as dev


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError("negative control accepted")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("artifact", type=Path)
    args = ap.parse_args()
    data = args.artifact.read_bytes()
    with ZipFile(io.BytesIO(data)) as z:
        m = json.loads(z.read("mechanical.json"))
        entries = [(p, z.read(p)) for p in z.namelist()]
    c = dict(pr=4, owner=123, digest="sha256:" + dev.digest(data),
             **{k: m[k] for k in ("revision", "run", "attempt")})
    dev.audit(c, data)
    comment = dict(issue_url=f"https://api.github.com/{dev.API}/issues/4",
                   user=dict(id=123, type="User"), body=dev.instruction(c))
    dev.approve(c, comment)
    for change in [dict(user=dict(id=124, type="User")), dict(user=dict(id=123, type="Bot")),
                   dict(issue_url=comment["issue_url"] + "0"), dict(body="Approved"),
                   dict(performed_via_github_app={"id": 123})]:
        reject(dev.approve, c, {**comment, **change})
    for field in ("revision", "run", "attempt", "digest"):
        changed = {**c, field: c[field] + "0"}
        reject(dev.approve, changed, comment)
        if field != "revision":
            reject(dev.audit, changed, data)
    for gate in m["gates"]:
        changed = {**m, "gates": {**m["gates"], gate: not m["gates"][gate]}}
        buf = io.BytesIO()
        with ZipFile(buf, "w") as z:
            for name, raw in entries:
                z.writestr(name, json.dumps(changed) if name == "mechanical.json" else raw)
        bad = buf.getvalue()
        reject(dev.audit, {**c, "digest": "sha256:" + dev.digest(bad)}, bad)
    print("Artifact and synthetic approval controls passed. All 15 gate changes rejected.")


if __name__ == "__main__":
    main()
