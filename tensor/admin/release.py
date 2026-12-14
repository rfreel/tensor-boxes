"""Offline eligibility check. No keys, promotions, or trust decisions from PRs."""

import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent / "v1"
ROOT = "b95fc46072db4fd2527dc0f7c39c3363d6c888a8e7dbd5764285ad355fd13aa0"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def pairs(xs):
    obj = dict(xs)
    require(len(xs) == len(obj), "duplicate key")
    return obj


def load(p):
    return json.loads(p.read_bytes(), object_pairs_hook=pairs)


def digest(p):
    require(p.is_file() and not p.is_symlink(), "not a regular file")
    return hashlib.sha256(p.read_bytes()).hexdigest()


def envelope(evidence, policy):
    require(digest(HERE / "contract.json") == ROOT, "contract drift")
    public = load(HERE / "contract.json")
    doc = load(evidence / "mechanical.json")
    require(doc["contract"] == ROOT and doc["promotion"] == "UNKNOWN", "wrong profile")
    require(set(doc["gates"]) == set(public["required"]), "wrong gate set")
    for key, value in doc["gates"].items():
        require(value is (key not in {"independent", "custody"}), key)
    require(re.fullmatch("[0-9a-f]{40}", policy["revision"]), "revision")
    for k in ["revision", "run", "attempt"]:
        require(doc[k] == policy[k] and doc[k], k)
    require(
        digest(evidence / "mechanical.json") == policy["mechanical_sha256"],
        "wrong receipt",
    )
    for path in ("pass1.log", "pass2.log", "replay/receipt.json"):
        f = evidence / path
        require(digest(f) == doc["evidence"][f.name], path)
    replay = load(evidence / "replay/receipt.json")
    require(
        replay["export"] == doc["export"] == digest(evidence / "replay/theorem.ndjson"),
        "wrong export",
    )
    require(replay["contract"] == ROOT and replay["diagnostic"] == "PASS", "bad replay")
    require(
        set(replay["replays"])
        == {"leanDefault", "paranoid", "lean4lean", "nanoda", "conLeche", "conRon"},
        "checker set",
    )
    for flags in replay["replays"].values():
        require(
            len(flags) == 2 and all(flag is True for flag in flags), "rejection missing"
        )
    for name, h in replay["evidence"].items():
        require(
            Path(name).name == name and digest(evidence / "replay" / name) == h, name
        )
    ids = policy["authors"]
    require(
        type(ids) is list and ids and all(type(i) is str and i for i in ids),
        "missing drafter",
    )
    roles = [policy[k] for k in ("review", "custody")]
    require(
        len({r["principal"].casefold() for r in roles} | {i.casefold() for i in ids})
        == len({i.casefold() for i in ids}) + 2,
        "role conflict",
    )
    require(len({r["key"].split()[1] for r in roles}) == 2, "same public key")
    return json.dumps(policy, sort_keys=True, separators=(",", ":")).encode() + b"\n"


def verify_roles(policy, message, signatures):
    with tempfile.TemporaryDirectory() as d:
        allow = Path(d) / "allowed"
        for role in ("review", "custody"):
            person = policy[role]["principal"]
            key = policy[role]["key"]
            require(
                re.fullmatch("[a-zA-Z0-9_.@-]+", person) and not person.startswith("-"),
                "principal",
            )
            require(re.fullmatch("ssh-ed25519 [A-Za-z0-9+/=]+", key), "public key")
            allow.write_text(person + " " + key + "\n")
            subprocess.run(
                [
                    "/usr/bin/ssh-keygen",
                    "-Y",
                    "verify",
                    "-f",
                    str(allow),
                    "-I",
                    person,
                    "-n",
                    "tensor-v1-" + role,
                    "-s",
                    str(signatures / (role + ".sig")),
                ],
                input=message,
                check=True,
            )


if __name__ == "__main__":
    # Installed and owned by a separate administrator on the verifier host.
    trust = Path("/etc/tensor-boxes/v1.json")
    for p in (trust.parent, trust):
        st = p.lstat()
        require(
            not p.is_symlink() and st.st_uid == 0 and st.st_mode & 0o022 == 0,
            "untrusted policy",
        )
    info = load(trust)
    payload = envelope(Path(sys.argv[1]), info)
    verify_roles(info, payload, Path(sys.argv[2]))
    print("Independent review and evidence custody verified for this replay only.")
