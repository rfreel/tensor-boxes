# General affine certificates

Development extension to PR 4 at f59760eb6bd3696075b299c82466719f47847882.
All additions live in this directory. The existing checker, compiler, imports,
trusted bundle, CI configuration, theorem targets and promotion policy stay fixed.

## Result

For a full binary cube with n bits, a finite ordered alphabet and at least
one output bit, a bounded integer-mask certificate of width k exists **if and
only if** k is the least width admitting an exact binary representation of all
future observations. See `Masks.exactWidth`. Competitors may use arbitrary
functions and need only recover a reading from the encoded state and the word.
The accepted implementation itself supplies affine single-command updates.

Every accepted certificate preserves all words, reaches every label, and
identifies two inputs precisely when their observations agree on every word.
Each of its 2^k labels must be distinguished by any exact implementation.
The alternative need not have a binary state space for this last bound.

## What is checked

All names below are in BehaviorRank.Affine. The proof imports the existing
Behavior.lean, including BehaviorRank.fromProbes and the unchanged Objectives.B.

| Original operation | Lean object | Consequence |
| --- | --- | --- |
| Machine masks and constant bit | Masks.Raw, Masks.decode, Map.eval | Row j selects column i at bit i, plus the bit at the input width. |
| code.rows and code.section | Masks.Witness.cert | k linear rows and k preimages, each strictly below 2^n. |
| apply, units, ones | Packed.runLane, applyLane, Rep | Lanes 0 through n−1 are unit inputs. Lane n is zero. Higher lanes vanish. |
| readout | checks_iff, Z.Exact.obs | Target output after encoding equals raw output. |
| step for each command | checks_iff, Z.Exact.next | Encoding commutes with each transition, including its bias. |
| right inverse | Packed.columnsSpec, section_iff | Unit preimages extend by XOR to a section on every label. |
| word, selected output, reading >> n | Packed.followRep, shiftTest, clearRep | Forward evaluation yields the selected reading XOR its value on zero. |
| accepted result | Packed.verify_iff, Packed.agree, sound | Packed and scalar decisions equal the full laws. The extracted words separate labels, so fromProbes applies. |
| lower bound and attainment | lower, states, sharp | Injection into any exact alternative, finite list bound, and padding for any larger binary width. |
| existence and encoding | complete, Packed.exists_iff, Masks.represent | Actual bounded words, linear section and encodable affine target exist. |

The key interpolation lemma is affExt. An affine map preserves the ternary
operation x XOR y XOR z. Subtracting its origin makes it linear. Induction on
the width then extends equality on unit vectors to the full cube. The proof
uses this restriction on **both** sides. An arbitrary nonlinear function can
agree at zero and every unit vector and differ elsewhere.

### Completeness and its limit

For fixed data, acceptance is equivalent to the shape and four full-domain
laws. For existence, start with no coordinates. With k independent readings,
maintain a surjective normalized observation map and words of length below k.
If any observation of length at most k varies on a fiber, two states in that
fiber give a direction that preserves all previous bits and flips the new one.
Append that reading. A section injects the label cube into the source cube,
so the width cannot exceed n. At stability the empty word gives the output,
and prepending each command to an existing probe gives the next label.
Composing with the linear section produces affine target masks. The use of
choice here proves existence without verifying a particular search algorithm.

An arbitrary correct encoding can still fail the format. In Boundary.lean the
source reports both bits and has no commands. The self-inverse change of basis
(x0 XOR x1, x1) preserves all behavior. On input (1,1) its first coordinate
is zero while either raw output is one. No probe can witness that coordinate.
Boundary.minimal and Boundary.impossible prove both claims.

### Boundary cases

Zero source width has a single state. Width zero needs no probes or columns.
Constant readings can have nonzero bias at width zero. With no commands only
the empty word is possible. Multiple outputs may use the same word with
different bit indices. A submitted word may have length n, though the existence
proof constructs lengths below k. The checker rejects k greater than n and
empty output arity. Finite types enforce command and bit bounds, arities and
lengths. There is no restriction to reachable initial states.

## Reproduction

Start at the repository root on Linux with the repository's Lean 4.36.0
release first on PATH, Cargo, Git, Python 3.11+ and Bubblewrap installed.
Use a fresh directory for each run. The frozen workflow specifies the archive
digest. The checker build pins both source revisions and applies the existing
declaration mismatch fixes.

```sh
set -euo pipefail
scratch=$(mktemp -d)
export REBUILT="$scratch/checkers"
bash tensor/v1/build-checkers.sh "$REBUILT"
bash work/behavior-rank/affine/check.sh "$scratch/affine-evidence"
bash tensor/v1/ci.sh "$scratch/frozen-evidence"
```

The affine script puts the rebuilt executables first and checks their source
revisions, patches and build outputs. Stock Lean4Lean and Nanoda have
previously panicked on corrupted declarations. A nonzero status alone cannot
distinguish an intentional rejection from a crash.
The development script builds in isolation from prior object files, lists the
axioms for every requested theorem, exports the proof terms, runs the existing
exhaustive simulator and the differential tests, and invokes the unchanged
replay.py. It also replaces six individual new proof terms by their theorem
types one at a time. A panic, absent checker or failed control leaves the
development run unsuccessful. A successful development run cannot promote.

### Correspondence boundary

Driver.lean receives one line per candidate. Fields are n, k, command count,
output count, source and target masks (outputs then command-major rows),
encoder rows, section columns, then each probe as output index, length and
command sequence. Both decision procedures consume the same parsed witness.
The Python side invokes the original verify independently. The tests use
the complete two-bit family from exhaustive.py, all one-bit source and
candidate combinations with one action and one output, and explicit boundary
cases. Malformed Python objects are tested separately.

The kernel checks Lean terms, including the packed natural-number operations.
It does not verify the Python runtime, prefix cache, dataclass validation,
transport, verify_box, decision diagrams, minimize, code generation, timings
or complexity. The correspondence tests check decisions on their stated
corpus. They cannot establish universal equivalence with Python.

### Replay integrity

The pinned regression fixes the original source dependencies, theorem roots,
export bytes and serialized input corpus. These checks detect changed inputs.
They never supply expected answers to the solver or skip a build or replay.
An intentional change to the proof or corpus needs fresh evidence and review
of the corresponding digest. Use Linux with Python 3.11+ at /usr/bin/python3.

Each invocation requires a fresh directory. It rebuilds the modules from
source, reruns the Python and Lean programs, and invokes the unchanged
upstream replay plus the targeted mutations. The additional log audit
requires all 48 outputs and challenges the acceptance rules with altered
return codes, panic messages, unrelated errors and wrong declaration names.
Nanoda gives no declaration name, so the audit requires its exact type
mismatch diagnostic and checks the mutated input separately.
The audit assumes a trusted host and checker build. A local patch can change
its own scripts and digests. The protected workflow and independent review
remain separate from this development evidence.
