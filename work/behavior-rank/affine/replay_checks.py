"""Additional checks on the pinned development run. No acceptance by exit code alone."""
import re
from hashlib import sha256

CHECKERS = {"leanDefault", "paranoid", "lean4lean", "nanoda", "conLeche", "conRon"}
TARGETS = ("sound", "sharp", "complete", "Packed.verify_iff", "Packed.accepted", "Masks.exactWidth")


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def corpus_ok(data, count):
    # Fixed input bytes, never precomputed decisions.
    require(count == 34865 and sha256(data).hexdigest() ==
            "1fcceaff80bfe95d0f6539558142c575e7c446c412606065300ebd759e11e90b",
            "case list changed or incomplete")


def verdict(tool, code, log, name=None):
    if tool not in CHECKERS or re.search(
        r"panic|timed? ?out|timeout|unsupported|declined|not implemented|segmentation fault|traceback",
        log, re.I
    ):
        return False
    if name is None:
        if code != 0 or re.search(r"reject|mismatch|invalid", log, re.I):
            return False
        success = {
            "leanDefault": r"Lean default kernel accepts the solution",
            "paranoid": r"Lean default kernel accepts the solution",
            "nanoda": r"Checked [1-9]\d* declarations with no errors",
            "lean4lean": r"checked [1-9]\d* declarations",
            "conLeche": r"con-leche: accepted [1-9]\d* declarations \(--verified\)",
            "conRon": r"con-ron: accepted [1-9]\d* declarations \(--verified\)",
        }
        return bool(log.strip()) and bool(re.fullmatch(success[tool], log.strip().splitlines()[-1]))
    if code != 1 or re.search(r"accepts the solution|accepted \d+ declarations", log):
        return False
    if tool == "nanoda":
        # The pinned patch reports a type mismatch without a declaration name.
        return log.strip() == "nanoda: declaration type mismatch"
    if tool == "lean4lean":
        return log.strip() == f"at {name}: kernel declaration type mismatch: thmDecl {name}"
    if tool in {"paranoid", "leanDefault"}:
        return (f"while replaying declaration '{name}'" in log and
                f"(kernel) declaration type mismatch, '{name}'" in log)
    if tool == "conLeche":
        return f"con-leche: invalid: type mismatch in theorem {name} [at theorem {name}," in log
    return f"con-ron: rejected: type mismatch in declaration [at thm {name}," in log


def check_logs(logs):
    targets = {"theorem": None, "invalid": "Z.Exact.obs"}
    targets.update({s: "BehaviorRank.Affine." + s for s in TARGETS})
    expected = {f"{k}.{s}.log" for k in CHECKERS for s in targets}
    require({p.name for p in logs.iterdir()} == expected, "missing or unexpected replay log")
    for tool in sorted(CHECKERS):
        for case, name in targets.items():
            path = logs / f"{tool}.{case}.log"
            code, log = path.read_text().split("\n", 1)
            require(verdict(tool, int(code), log, name), f"wrong diagnostic in {path}")
            # Challenge the validator against changes to each genuine observation.
            require(not verdict(tool, 1-int(code), log, name), "wrong exit status accepted")
            require(not verdict(tool, int(code), "PANIC\n" + log, name), "panic accepted")
            if name is not None:
                require(not verdict(tool, 1, "unrelated mismatch", name), "unrelated failure accepted")
                if tool != "nanoda":
                    require(not verdict(tool, 1, log, name + ".wrong"), "wrong target accepted")
