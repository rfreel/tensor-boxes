"""Local development snapshot only. No publishing or promotion operations."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile, ZIP_DEFLATED

REPO = "rfreel/tensor-boxes"
API = f"repos/{REPO}"
CONTRACT = "b95fc46072db4fd2527dc0f7c39c3363d6c888a8e7dbd5764285ad355fd13aa0"
WORKFLOW = ".github/workflows/tensor-contract.yml"
WORKFLOW_HASH = "1f269e151fce96b4773a204d2b011d81f60cdfb15c855ec8f73bb3e29937b520"
EXTERNAL = {"independent", "custody"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def github(path):
    return subprocess.check_output(["gh", "api", "--hostname", "github.com", f"{API}/{path}"])


def get(path):
    return json.loads(github(path))


def git(*args):
    return subprocess.check_output(["git", "--no-replace-objects", *args])


def candidate(pr, run):
    p = get(f"pulls/{pr}")
    r = get(f"actions/runs/{run}")
    repo = p["base"]["repo"]
    require(p["number"] == pr and p["state"] == "open" and p["base"]["ref"] == "main"
            and repo["full_name"] == REPO and repo["id"] == r["repository"]["id"] == 1495914405
            and repo["owner"]["id"] == 12848684, "wrong repository or PR")
    head, merge = p["head"]["sha"], p["merge_commit_sha"]
    require(r["id"] == run and r["event"] == "pull_request" and r["path"] == WORKFLOW
            and r["head_sha"] == head and r["status"] == "completed"
            and r["conclusion"] == "success", "stale or failed workflow")
    parents = [line[7:].decode() for line in git("cat-file", "-p", merge).split(b"\n\n", 1)[0]
               .splitlines() if line.startswith(b"parent ")]
    require(parents == [p["base"]["sha"], head], "wrong merge parents")
    require(digest(git("show", f"{merge}:{WORKFLOW}")) == WORKFLOW_HASH, "workflow drift")
    require(not git("diff", "--name-only", p["base"]["sha"], merge, "--",
                    ".github", "tensor", "AGENTS.md"), "protected files changed")
    attempt = r["run_attempt"]
    name = f"tensor-{merge}-{run}-{attempt}"
    artifacts = get(f"actions/runs/{run}/artifacts")["artifacts"]
    a, = [x for x in artifacts if x["name"] == name and not x["expired"]]
    return dict(pr=pr, head=head, revision=merge, run=str(run), attempt=str(attempt),
                artifact=a["id"], digest=a["digest"], owner=repo["owner"]["id"])


def audit(c, data):
    require("sha256:" + digest(data) == c["digest"], "artifact digest")
    contract = git("show", c["revision"] + ":tensor/v1/contract.json")
    require(digest(contract) == CONTRACT, "contract drift")
    required = json.loads(contract)["required"]
    with ZipFile(io.BytesIO(data)) as z:
        require(len(set(z.namelist())) == len(z.namelist()) and z.testzip() is None, "archive")
        m = json.loads(z.read("mechanical.json"))
        require(all(m[k] == c[k] for k in ("revision", "run", "attempt"))
                and m["contract"] == CONTRACT and m["promotion"] == "UNKNOWN", "receipt")
        require(len(required) == 15 and set(m["gates"]) == set(required)
                and all(m["gates"][k] is (k not in EXTERNAL) for k in required), "gates")
        for path in ("pass1.log", "pass2.log", "replay/receipt.json"):
            require(digest(z.read(path)) == m["evidence"][Path(path).name], path)
        r = json.loads(z.read("replay/receipt.json"))
        require(r["contract"] == CONTRACT and r["diagnostic"] == "PASS"
                and r["coverage"]["assigned"] == r["coverage"]["checked"] == 7
                and r["export"] == m["export"] == digest(z.read("replay/theorem.ndjson")),
                "replay identity")
        require(set(r["replays"]) == {"leanDefault", "paranoid", "lean4lean", "nanoda",
                                      "conLeche", "conRon"} and all(
            len(pair) == 2 and all(v is True for v in pair) for pair in r["replays"].values()
        ), "checker failure")
        for name, h in r["evidence"].items():
            require(Path(name).name == name and digest(z.read("replay/" + name)) == h, name)
    return m


def instruction(c):
    return "/approve-development " + digest(json.dumps(c, sort_keys=True).encode())


def approve(c, comment):
    require(comment["issue_url"] == f"https://api.github.com/{API}/issues/{c['pr']}"
            and comment["user"]["id"] == c["owner"] and comment["user"]["type"] == "User"
            and comment.get("performed_via_github_app") is None
            and comment["body"].strip() == instruction(c), "missing exact owner approval")


def package(pr, run, comment_id):
    c = candidate(pr, run)
    data = github(f"actions/artifacts/{c['artifact']}/zip")
    receipt = audit(c, data)
    if comment_id is None:
        print(json.dumps(c, indent=2))
        print("Development only. No promotion. Owner may comment on this PR with")
        print(instruction(c))
        return
    comment = get(f"issues/comments/{comment_id}")
    approve(c, comment)
    dest = Path(f"DEVELOPMENT-{c['revision']}-{run}-{c['attempt']}.zip")
    with tempfile.TemporaryDirectory(dir=".") as tmp:
        staging = Path(tmp) / "snapshot.zip"
        with ZipFile(staging, "x", compression=ZIP_DEFLATED) as z:
            with z.open("source.tar", "w") as stream:
                with subprocess.Popen(["git", "--no-replace-objects", "archive", "--format=tar",
                                       c["revision"]], stdout=subprocess.PIPE) as proc:
                    for block in iter(lambda: proc.stdout.read(1024*1024), b""):
                        stream.write(block)
                    require(proc.wait() == 0, "source archive")
            z.writestr("frozen-ci.zip", data)
            z.writestr("DEVELOPMENT.json", json.dumps(dict(candidate=c, receipt=receipt,
                       approval=comment["html_url"], verified_promotion=False,
                       scope="Frozen CI only. Owner approval is not independent review or custody."),
                       indent=2))
        require(c == candidate(pr, run), "candidate changed while packaging")
        approve(c, get(f"issues/comments/{comment_id}"))
        dest.hardlink_to(staging)
    print(dest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pr", type=int)
    parser.add_argument("run", type=int)
    parser.add_argument("--comment", type=int)
    args = parser.parse_args()
    package(args.pr, args.run, args.comment)
