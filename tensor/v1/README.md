# Tensor boxes execution contract v1

This is a private, offline development replay. The only solver input is a JSONL file of certificate references. Neither arbitrary source code nor self-reported checker results are accepted. A correct replay can exit 0. This package cannot publish a proof or establish a blind discovery result.

## Run

Use Linux with Python 3.11+ and the real Lean 4.36.0 release bin directory first on PATH. Include leanexport, leanchecker, leanchecker-paranoid, lean4lean, nanoda_bin, con-leche and con-ron. The tested Linux release tar.zst SHA-256 is 2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb. Bubblewrap is used for a diagnostic probe. Run in an otherwise trusted workspace. Pick a fresh output directory each time.

    python3 test.py
    sh run.sh replay example.jsonl my-replay
    sh run.sh promote example.jsonl my-promotion

The last command must exit 2. A missing prerequisite or malformed input must never count as success. Use release-controlled run.sh and contract.json in a read-only trusted job, never copies supplied by a candidate PR. The contract SHA-256 is in ROOT. Pin it and the launch environment out of band. The bundled hashes are reproducibility aids, not signatures. Protect the checker source, logs, job definition and destinations from the solver. No GitHub settings have been changed.

## Contract

Every ID in solver.jsonl must occur exactly once. Each result has exactly three fields. The side is prove or refute with the matching frozen certificate name, or unknown with null certificate. Duplicate keys, altered IDs, absent rows and side swaps fail. Do not give example.jsonl, the registry or proof sources to a blind solver. This is a replay harness with a known answer key. It is trivial to copy that key. It tests bookkeeping and proof checking only.

The runner rechecks source hashes and reconstructs a Lean bundle from the archive in a fresh directory. It checks the pulse statements against their frozen source types and bridges each digit theorem to an existential mismatch. It audits the named axioms, tests a well-typed control, a True stub and a forged axiom, then exports all fourteen named declarations and checks that the export contains them. The same export is replayed on six checker binaries. A second export replaces the first theorem proof by its type. Both exports must give the expected response for clean rejection credit. A panic earns no such credit. The two binaries based on Lean have shared lineage. Six invocations do not establish six independent implementations.

The receipt gives each checker two bits in order, intact acceptance and clean rejection. The checked count measures valid references in a complete registry replay. Unknown rows stay in the denominator. The development score is half the average family rate plus half the worst. Gate.advance separately requires a strict mean improvement, no worst-family regression and zero false acceptances on a common integer scale. No score feeds promotion.

## What Lean establishes

src/Gate.lean proves that a certificate for the exact proposition and side yields the corresponding proof or negation. They cannot coexist. Every one of the 15 required checks is necessary. Any missing one denies eligibility and all true is feasible. final/Decision.lean checks the observed denial. These results are conditional on the supplied observations. The host, source translation, evidence capture and reviewer independence are outside the Lean proof.

Goals.lean separately declares the research targets and proves a general separation lemma. For an exact alternative representation, equal codes imply equal observable quotient labels. A and D are open obligations in this package. B and C are parameterized interfaces requiring independently fixed instances, nonvacuity, and separate cost or grammar evidence. E is the conditional soundness theorem. To check Goals.lean from this trusted release, run:

    python3 build.py
    lean -o Bundle.olean Bundle.lean
    LEAN_PATH=. lean Goals.lean

## Evidence and remaining gates

final/ contains the intact export, logs and receipt. strict/ records the promotion attempt. The diagnostic sandbox could not create its network namespace. Neither strict comparator pass, independent review nor sealed custody was established. The production promoter must obtain all of these in a clean reviewer-owned environment. This profile deliberately has no override or publishing authority. No CI integration, unseen-family test, formal proof of Python, or full ten-linter run is claimed.

The source snapshot is https://github.com/rfreel/tensor-boxes/tree/5f669d48e5b229e60e94ba849bf63b20eab2bd3a. Five.lean comes from descent/strategy. Positive combines the four pulse staging files without local imports. Negative comes from ledger/refutations. The two txt files are frozen challenge inputs containing statement holes. Only the extracted types enter the proof. The archived cases predate this evaluation.
