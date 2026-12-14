import sys

from common import candidate, db, model
from falsify import audit, sweep


def run(i):
    with db.lock():
        xs = db.frozen(i)
        db.check(
            db.state(xs) == "Proposed" and xs[-1]["kind"] == "proposal",
            "no fresh proposal",
        )
        c = candidate(i)
        db.check(c["model"] == model(i), "wrong model")
        hold = sweep(c)
        control = audit(c, 3, True)
        failed = False
        for row in hold:
            if row["n"] is not None or row["target_n"] is not None:
                failed = True
                db.add(
                    i,
                    "counterexample",
                    m=row["m"],
                    witness=row,
                    grammar=c["grammar"],
                    coeff=c["coeff"],
                    status="target_suspect"
                    if row["target_n"] is not None
                    else "candidate_killed",
                )
        if control["target_n"] != 0 or control["n"] is None:
            db.add(
                i,
                "control_failure",
                coeff=c["coeff"],
                control=control,
                status="rejected_proves_too_much",
            )
            return False
        db.add(
            i,
            "control_pass",
            control="no_toggle_m3",
            witness=control,
            status="false_control_rejected",
        )
        if failed:
            return False
        db.add(
            i,
            "heldout_pass",
            "Quarantined",
            samples=hold,
            synthesis=xs[-1]["synthesis"],
        )
        return True


if __name__ == "__main__":
    sys.exit(0 if run(sys.argv[1]) else 1)
