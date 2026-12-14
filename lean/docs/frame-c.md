# Frame C operations

See [ledger](../../LEDGER.md), [rules](../../AGENTS.md) and [diagnostic evidence](../../harness/evidence).
The existing v0.1.0 projects remain historical imports. They have no promotion status here.

## Current result

| ID | Training and quarantine | Independent mathematical object | State |
|---|---|---|---|
| pulse | Affine offset m, no held-out mismatch | Unbounded induction on time for every width at least three | Staging |
| pulse_delayed | Same fit, smallest tested mismatch m=8, n=0 | [Lean negation](../../ledger/refutations/pulse_delayed_disprove.lean) of a planted false control | Staging |

These are engineering fixtures. Each comparison killed a True replacement and an extra axiom.
Both diagnostic runs passed two six-checker comparisons and a six-checker export replay.
Lean 4.36 exposes lean4export as leanexport and requires challenge_module and
solution_module in comparator.json. The exporter identity and file SHA appear in each log set.
Only exported digests are tracked for diagnostics. Strict promotion stores the actual export.

The local nested sandbox refused UID mapping. The outer read-only, network-isolated
sandbox directly verified EACCES on Challenge.lean. Diagnostic mode explicitly
disables the inner sandbox. No diagnostic receipt can enter promotion.
The strict positive publication path has not been verified here.

## Ordinary work

Use Linux, Git, Python 3.10+, Lean 4.36.0 including its bundled checkers, Bash,
bubblewrap, util-linux, coreutils, OpenSSH and /usr/bin/python3. Run from the repo root.
The library build covers only the small trusted interface. Targets use disposable projects.

```sh
(cd lean && lake build)
python3 harness/check.py
python3 harness/tests.py
python3 harness/ledger.py wake
python3 harness/ledger.py zoom affine
python3 harness/ledger.py rebuild
```

1. Create a new lowercase ID under lean/challenges. Supply Challenge.lean,
   comparator.json, audit.md and model.json following the pulse example. No imports.
   Use namespace Runs, one terminal theorem target and the exact placeholder form
   shown there. Inspect subtraction, distinctness, nonemptiness and correspondence
   with the empirical model. Freeze before exploring anything. Commit the freeze.
2. Run discovery in an untrusted checkout. Never execute factory code in a reviewer
   checkout. The two machines use a pulse or delayed toggle. The adapter also accepts
   constant output. Search fits affine offsets, with the same transition for every
   starting phase and bit. This is a narrow working adapter. Other families need
   an explicit model, control, observation and independent falsifier. WirePlan and
   QuotientBackend.linear are separately tested. This trial uses the finite ROMDD path.
3. The scalar oracle tests four periods per held-out width. Bisection finds the first
   failing position within each width. A rejected coefficient pair is excluded on retry.
   A true-target suspicion stops automated fitting. Confirm the witness independently.
   A constant-output negative control must actually fail. Empirical acceptance never
   entails an unbounded claim.
4. Use stage.py begin before each attempt. Copy the challenge's definition prefix,
   close the namespace in Algebra.lean, then write Seed, Lift and Solution with
   only the immediately preceding module imported. No generated Lean is imported.
   For a refutation, prove the negation of the unchanged statement. The harness
   forms its comparator goal mechanically in the disposable project. Save the
   concatenation of all four modules without import lines at
   ledger/refutations/ID_disprove.lean. The review gate checks byte agreement.
5. Log a failed draft before retrying. Use finish for a complete draft. The tenth
   failed attempt escalates to human review with the shortest recorded obstruction.
   A broken statement requires a logged retraction and a fresh ID ending in _v2.

```sh
python3 harness/ledger.py freeze ID
# Commit the frozen target and ledger first.
python3 factory/cycle.py ID
# Or run factory/propose.py ID then factory/quarantine.py ID separately.
python3 harness/stage.py begin ID
# Write the four modules. On failure use the following command before another begin.
python3 harness/stage.py fail ID "smallest observed obstruction"
# After a successful draft
python3 harness/stage.py finish ID
harness/diagnose.sh ID
# To withdraw a flawed statement
python3 harness/ledger.py retract ID "reason"
```

Running cycle.py without an ID considers all registered targets. No schedule is installed.
The read-only GitHub job validates history on pushes and pull requests. It never publishes.
The raw ledger is serialized with flock. Canonical JSON lines form a SHA-256 chain.
The cache is expendable. Wake reads four recent events plus at most a logarithmic
number of aligned blocks. Zoom uses byte offsets to verify and read matching raw
obstructions. Rebuilding or validating the full history scans the log.
Ledger files are tamper-evident relative to a trusted Git base, not write-once storage.
After interruption, inspect any partial state before continuing. Run
`python3 harness/check.py FULL_BASE_SHA` against a trusted earlier commit.

## Independent publication

Provision an independent reviewer account on a clean host. The root-owned
/etc/tensor-boxes/reviewers file must use OpenSSH allowed_signers format with
the reviewer's Unix login as principal. Neither it nor its directory may be
group- or world-writable. Keep private keys outside the repository.
Verify identities independently. A login name alone cannot distinguish two
people sharing an account. Use trusted Git and Lean binaries, a clean environment,
a fresh checkout of the exact reviewed commit, and a separately reviewed harness.
The reviewer must audit the original statement and empirical adapter before signing.

```sh
id=pulse
commit=$(git rev-parse HEAD)
mkdir -p "$HOME/.tensor-boxes"
printf 'frame-c-v1 %s %s\n' "$commit" "$id" |
  ssh-keygen -Y sign -f "$HOME/.ssh/review_key" -n tensor-boxes > "$HOME/.tensor-boxes/$commit-$id.sig"
harness/promote.sh "$id"
python3 harness/check.py "$commit"
```

Only the independent reviewer performs these steps. The script refuses an author
account, dirty checkout, invalid signature or stale seal. Each strict run starts
from scratch. Stock nested sandbox support is required. The gate copies only
the specified Lean modules and frozen metadata. A failing gate records a failure.
Publication moves the checked proof with its logs, manifest and signed request to
lean/proved and appends a terminal event. Negations use Refuted. Review and commit
the complete change together. To verify a future publication in hosted CI, supply
the trusted public reviewer policy on the runner. Absence fails closed.

Protect the base branch and reviewer policy separately. This branch does not
change GitHub organization settings, enforce host permissions or appoint a reviewer.
The scripts cannot defend against an administrator rewriting both Git history
and verification code. Do not run an unreviewed branch with signing credentials.
