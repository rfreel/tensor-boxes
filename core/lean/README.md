# Recursive tensor quotients in Lean 4.36.0

The main result is Z.recursiveIso in Solution.lean. For every finite binary
tree of deterministic regions, minimizing the children before joining and
minimizing their parent gives the same observable machine, up to a bijective
renaming of states, as minimizing the full system. The bijection preserves the
initial encoding of every raw state, every output and every transition.
Z.noSmaller embeds this quotient into every alternative exact machine.

## How to read the proof

Spec.lean contains the shared mathematical definitions. The raw system is the
product of the children's raw states. Only public observations and an external
command enter the wiring function. Both children update from the same snapshot.
An action word is a finite list, including the empty list. A behavior records the
output after every such word. The reduced state space consists exactly of the
behaviors realized by some raw state. The transition prefixes one action to the
remaining word. The proof constructs this transition and its witness.

Z.allWords proves that commuting with a step and preserving outputs is enough
to preserve every word. Z.combine shows that both children receive the same
commands before and after replacement. Z.recursiveMinimum applies this argument
by structural induction. Its conclusion includes surjectivity and both directions
of equality of labels iff indistinguishability. Z.uniqueMin constructs an
isomorphism using representatives. This also rules out extra redundant states.
Z.invariantMask separately handles a restriction defined by a public observation
predicate, given transition closure in both machines. A fork does not
automatically impose a mask.

Z.finiteDiscovery verifies executable Lean code. It begins with pairs whose
outputs agree and deletes pairs with a successor outside the current relation.
Filtering can only remove pairs. If the length stays unchanged the list is
fixed. Its starting length therefore bounds the number of strict rounds.
The proof shows that equivalent pairs survive and that every pair remaining
at stability agrees on every word. Z.executableMatchesTree ties this procedure
to the recursive theorem given exhaustive lists and decidable equality.
Example.lean actually runs the finite solver on a leaf and on two coupled
leaves. The last check compares the entire resulting relation with parity.

Z.contextStep proves that equal rows of a parent classification correspond
to interchangeability over every sibling and exterior, assuming the parent
classification is exact in its exterior. Swap arguments for columns.
Z.contextNecessary and Z.contextSufficient establish the lower bound on
separate messages and the sufficiency of substituting equal rows and columns.
Z.contextNotAutonomous is a counterexample. The sensor reads x AND y.
When y is false the update flips x, otherwise it keeps x. The current
sensor survives either update, yet a function of the row for x alone cannot
predict the next row without the exterior. This is an initialization result.

## Concrete tensor system

The second project in tensor/ pins the identical Spec and Solution sources
and extends them with a matrix-level model. TensorSpec.lean transcribes
the previous wave example's option order, update arrays and routing table.
Matrix composition multiplies the right matrix by the left. Identity represents
false and the swap matrix represents true. Z.tablesExact checks the two
leaf tables, the dispatch table and the matrix identity by exhaustive cases.
Z.matrixTrace proves equality after every input word at every depth.
Z.matrixFour identifies the minimal matrix quotient bijectively with two bits,
the aggregate visible and delayed parities. Z.feedbackMinimum proves their
transition is (v,h) mapped to (h, v XOR command). The current and next
observations recover both bits. At depth seven the 128 four-state leaves
give 2^256 states and exactly four behavior classes.

## Scope

This is a proof of the specified mathematics. It does not verify the previous
Python decision diagrams, code generator, parser, simulator, runtime or memory
cost. The finite pair algorithm explicitly takes exhaustive lists. The
mathematical compiler uses realized traces. Its functional state type is a
semantic construction, not an efficient executable enumeration algorithm.
The proofs impose no finite bound on the state spaces of the abstract tree.
The matrix family has a full binary shape. Arbitrary hidden coupling, external
side channels, continuous dynamics and approximate equivalence are outside
the claim. Minimum means state cardinality for exact deterministic behavior,
not minimal program size or a minimum physical implementation.

## Verification and trust boundary

The public reference is https://github.com/openai/math/tree/main/lean/ComparatorChallenges
and the tool migration is documented at https://github.com/leanprover/comparator.
This is a locally authored project using the public challenge/solution pattern.
It has no OpenAI review or endorsement. Each project has a frozen challenge,
a comparator configuration with no definition holes, and a separate solution.
The two challenge files intentionally use placeholder proofs. Neither solution
imports a challenge. All shared definitions are pinned in target.sha256.
There are 13 primary targets and 3 matrix targets. Across the two solution
modules there are 33 named theorems including helper results, counting the
shared file once. The only permitted axioms are propext, Quot.sound and
Classical.choice. No Mathlib, native_decide or custom axioms are used.

Use Lean 4.36.0. From a fresh copy on Linux with bubblewrap available, run
./replay.sh for the preferred stock sandbox path. For kernel-only replay of
the bundled theorem closure, use

    leanchecker --silent --from-export tensor/solution.ndjson

For a standalone build and audit of the core, run ./test.sh. The second
project's export.sh reconstructs the combined proof export after building.
The two copies of the core are checked byte for byte. A local hash manifest
detects edits relative to the package. It is not a signed timestamp.

In this execution environment the default Lake sandbox could not start.
The root mount lacked expected mount points and the host denied the
NETLINK_ROUTE socket used to initialize loopback. The included isolated.sh
runs the trusted project under a separate Linux network namespace and
bubblewrap, with read-only source, a writable .lake directory and a private
temporary directory. Lake's internal per-command sandbox was disabled inside
this outer sandbox, which explains the warning in the logs. This differs from
Lake's strictest isolation guarantee. Do not use this fallback for untrusted
submissions. The comparator itself and all kernel executables were unmodified.
The release archive SHA-256 matched the GitHub release metadata.

The captured comparator runs are evidence/clean.log and evidence/isolated.log
for the core and evidence/tensor1.log and evidence/tensor2.log for the matrix
extension. Each checks statements, permitted axioms and replay in Lean's
default and paranoid checkers, lean4lean, nanoda, con-leche and con-ron.
These share an exporter and are not six independent mathematical reviews.
The exact combined theorem closure was separately checked in
evidence/tensor-all.log. The serialized closure excludes sorryAx.
The challenge warning lines refer to the intended statement templates only.

The negative tests use disposable copies. One replaces the four-state
conclusion with True. The other admits the original theorem. Both compile.
The comparator rejects the first for changing the statement and the second
for using sorryAx. See evidence/negative2.log. A build alone would miss both.

The extra full core project replay (evidence/project.log) also passed all six
checkers. Its broad environment includes an unused sorryAx declaration that
nanoda explicitly skipped. Lake's final dependency check found just the three
allowed axioms. No such declaration occurs in the combined targeted export.
