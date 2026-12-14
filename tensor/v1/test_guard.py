import subprocess
import tempfile
from pathlib import Path

guard = Path(__file__).with_name("guard.py").resolve()
with tempfile.TemporaryDirectory() as d:

    def git(*args):
        subprocess.run(["git", "-C", d, *args], check=True, capture_output=True)

    git("init", "-q")
    git("config", "user.email", "test@example.invalid")
    git("config", "user.name", "test")
    git("commit", "--allow-empty", "-qm", "base")
    for n, (path, permit) in enumerate(
        [
            ("source.py", True),
            ("AGENTS.md", False),
            ("sub/AGENTS.md", False),
            ("tensor/v1/verify.py", False),
            ("lean/proved/p/Solution.lean", False),
            (".github/workflows/alternate.yml", False),
            ("harness/tests.py", False),
            ("linked", False),
        ]
    ):
        p = Path(d) / path
        p.parent.mkdir(exist_ok=True, parents=True)
        if path == "linked":
            p.symlink_to("source.py")
        else:
            p.write_text(str(n))
        git("add", "--", path)
        git("commit", "-qm", "case")
        r = subprocess.run(
            ["python3", "-I", str(guard), "HEAD^", "HEAD"],
            cwd=d,
            capture_output=True,
            check=False,
        )
        if (r.returncode == 0) != permit or (
            not permit
            and b"Requires separate" not in r.stderr
            and b"nonregular" not in r.stderr
        ):
            raise ValueError((path, r.stderr))
    print("Allowed a source change and rejected seven protected-path mutations")
