"""Ephemeral test keys and a synthetic message only. Never signs real receipts."""

import subprocess
import tempfile
from pathlib import Path

from release import verify_roles

with tempfile.TemporaryDirectory() as d:
    root = Path(d)
    policy = {}
    msg = b"unit test only"
    for role in ["review", "custody"]:
        path = root / role
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", str(path)], check=True
        )
        policy[role] = {
            "principal": role,
            "key": " ".join(path.with_suffix(".pub").read_text().split()[:2]),
        }
        sig = subprocess.check_output(
            [
                "ssh-keygen",
                "-Y",
                "sign",
                "-q",
                "-n",
                "tensor-v1-" + role,
                "-f",
                str(path),
            ],
            input=msg,
        )
        path.with_suffix(".sig").write_bytes(sig)
    verify_roles(policy, msg, root)

    def must_fail(message):
        try:
            verify_roles(policy, message, root)
        except subprocess.CalledProcessError:
            return
        raise RuntimeError("unexpected signature acceptance")

    must_fail(msg + b"changed")
    (root / "review.sig").write_bytes((root / "custody.sig").read_bytes())
    must_fail(msg)
    print("Test signatures verified. Substitution and tampering rejected.")
