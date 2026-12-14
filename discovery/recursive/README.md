# Certified recursive invariant discovery in Lean 4

Start with results.csv for individual conclusions and counterexamples.
Math/ is the cleanest freeze test. Its complete inference and proof pipeline
was fixed before drawing the parameters. The root contains a public benchmark
and generated tensor tests. Supplement/ covers each initial state of the two
unsupported public models. All three directories are independent Lean projects.

## What passed

| Batch | Systems | Proved | Refuted | Reachable rows |
|---|---:|---:|---:|---:|
| Public single-start systems | 5 | 12 | 2 | 25 |
| Recursive tensor trees | 4 | 6 | 6 | 40 |
| Mathematical parameter instances | 6 | 13 | 9 | 75 |
| Supplemental initial-state branches | 4 | 6 | 2 | 104 |

The 56 obligations include separate starts and repeated templates. There
are 37 positive and 19 negative answers. These are finite-state instances.
The proofs quantify over arbitrarily long runs. No open-problem solution,
out-of-distribution success rate or speedup follows from these counts.

An example in Math/Inputs.lean uses (x,y,t) initially (0,1,0) and the update
(y,(x+y) mod m,(t+1) mod 4). For m=9 every reachable state with x=0
has t=0. For m=8, six steps give (0,5,2), refuting the corresponding claim.
These are proofs about the explicit modular recurrences. The other
families apply rotations and reflections to pairs of vertices and redistribute
chips on a three-node graph. In the public resource protocol, lock acquisition
in opposite orders admits the deadlock witness [3,0]. Enforcing a common
order rules it out. Names in results.csv are local to each project.
For the tensor rows use the root project.

## Proven interface

Model.lean gives the definitions. Engine.lean contains the new proofs.

* D.least shows that every inductive invariant containing the start contains
  the reachable states. D.exactSet and D.exactCertificate identify the
  strongest such invariant by extension. For each emitted table, a certificate
  proves initial membership and closure. A word reaching each row proves
  the reverse inclusion. A strict overapproximation therefore fails exactRows.
* D.verdict and D.total prove soundness of definite answers and completeness
  with a sufficiently large bound on the number of reachable states.
  Each nonterminal expansion adds a fresh state. The fuel bound uses a
  finite cover only in the proof. Reachability may be finite even when
  the ambient state type is infinite. D.test returns none on inconclusive
  exhaustion. The command-line generator aborts if closure is missing.
* D.grammarExact and D.selectExact prove both directions for any supplied
  finite list of Boolean state predicates. An invariant here is true on
  all reachable states. An individual clause need not be inductive alone.
  The harness tests pairwise exclusion of transition guards and equalities
  to initial component values, or pairs of register-value tests. The
  certificate for auxiliary proves their selected conjunction. No rule
  requires an auxiliary clause to prove the target. Four mathematical
  instances returned an empty conjunction. In each, exactRows carries the
  substantive invariant. Clause counts include redundant and tautological
  entries. They do not measure novelty.
* D.recursiveExact and D.recursiveDecision handle finite binary plans with
  sufficient local bounds. Each child computes its own reachable set. The
  product of the two sizes bounds the parent search. The executable never
  constructs the whole product to obtain the bound. Only states encountered
  from the parent start are expanded. Invalid routed actions stutter.
  Each fork reads a common snapshot. Worst-case reachability can still
  cover the whole product, and the budget computation can repeat work.
* D.pairTotal and D.distinguish decide equivalence by synchronized exploration
  and guarantee a distinguishing finite word on failure. D.quotientSafety
  connects reachability to the earlier Z.recursiveMinimum theorem for
  observation-based wiring. D.necessary witnesses the need for distinct
  canonical labels. Z.noSmaller in Solution.lean concerns state cardinality
  for exact observable behavior. A general D.fork can read raw state. A
  local quotient cannot be substituted through such a route without an
  exactness argument. The executable benchmark uses reachable sets and
  local size bounds. It does not compute a minimized machine at every node.
  Only the tensor cases exercise nested plans directly. Theorem coverage
  of arbitrary tree depth is separate from those small experiments.

## Reproduce

Use the pinned Lean 4.36.0 release with its checker executables, Python
3.12 and PyYAML 6.0.3, bash and Linux core utilities. The MIT-licensed
ProofTrail sources and license are included. No Mathlib is needed.
From a fresh extraction run the following commands as needed.

    lake build Answers
    bash rerun.sh
    bash rerun.sh full
    bash negative.sh
    bash ask.sh examples/counter/safe_counter.yaml outer

The default replay regenerates each project in a temporary directory,
compares the generated models, answers, challenge, transcripts, reference
and axioms, and rechecks all three exports. Full also performs two new
paranoid comparisons per project with isolated.sh. Use the argument stock
instead of full for Lake's normal sandbox. ask.sh accepts a trusted
single-start model in the supported ProofTrail fragment. It writes a
new temporary project. Omit outer for the stock sandbox. Use the wrapper
only on trusted material. This package does not sandbox Python parsing.

Read the signed propositions in Challenge.lean alongside Inputs.lean.
The only intentional placeholders are in the separate challenges.
Answers.lean imports the input definitions and the engine. It imports no
challenge. The verifier uses decide +kernel, with no native_decide or
extra axioms. Every negative safety answer replays a concrete action list.
A reachability query is encoded as the safety claim that its target is
never reached. Its polarity is reversed in results.csv. The explicit
existence witness is also independently replayed. Deadlock is checked
against the original guards before disabled actions become stutters.
Temporal response and CTL properties were excluded in advance. Their
names appear in reference.json. The externally authored files can contain
expected results in comments or descriptions. The inference input contains
only the machine, predicates and candidate grammar.

## Freeze record and failures

1. The initial freeze.sha256 hashes the engine, generator, translator,
   reference, selection code, parser and protocol. Its SHA-256 starts
   68d12bcc1549. File contents of the held-out examples were first
   opened after the freeze. The upstream archive was downloaded beforehand
   for training and shared parser code. No blind independent curator
   or externally timestamped commit was available.
2. test.sh preserves the failed first attempt. It stops on multiple starts.
   batch.sh uses the frozen functions on all eligible single-start cases.
   Supplement/split.sh expands every multi-start input into every legal
   single-start branch and checks the aggregate with the upstream verifier.
   The grouping is checked in Python. The individual branches are Lean
   theorems. This is supplemental evidence outside the original input domain.
3. The unmodified source proofs built, but the exported proofs failed replay
   on strings. See original.txt, evidence/rejected.log and first-replay.log.
   replay_adapter.py applies one uniform definitional wrapper around all
   decisions. It puts String.ofList and Char.ofNat explicitly in the proof
   dependency graph. No target, computed table, witness, or decision changed.
   The original failure prevents calling this first pipeline a clean
   end-to-end freeze. The exact cause of the kernel discrepancy has not
   been independently diagnosed.
4. Math/second.sha256 pins the original freeze, wrapper, generator and
   test scripts before a second draw. Its SHA-256 starts 2527b903b98a.
   No post-draw changes were made to this pipeline. The parameters were
   unseen. The families and hypotheses were designed in advance. The two
   seed files use hash-derived drand signatures, with raw responses under
   evidence/. BLS authenticity, freshness and external timing are unverified.
5. The three final projects each passed two clean Lake comparator --paranoid
   runs, covering Lean default and paranoid, lean4lean, nanoda, con-leche
   and con-ron. The comparator checks the core interface and every signed
   claim. The separate full export adds exactRows and auxiliary for every
   input. Check evidence/pass1.log, pass2.log, axioms.log and export.log.
   Lake's stock sandbox failed mounting /root on this host. An outer
   bubblewrap process with network namespaces, read-only source and writable
   build cache replaced inner sandboxing. See isolated.sh and stock.log.
   The inner warning is real. This follows the public OpenAI challenge
   pattern with different isolation. No OpenAI review or endorsement occurred.
6. The checker rejects a theorem replaced with True and a missing proof.
   Attacks.lean checks exhaustion, incomplete tables, finite distinguishing
   observations and an equivalent pair. check.py corrupts graph fields
   and compares every transition and property label to the separate
   reference. The translator and upstream reference share an input parser.
   summary.py independently recomputes all mathematical transitions from
   arithmetic. The tensor reference uses a flat four-register simulator.
   The kernel checks the Lean model. The YAML-to-Lean correspondence is
   empirically audited, without a machine-checked compiler correctness proof.

## Sources

* https://github.com/openai/math/tree/main/lean/ComparatorChallenges
* https://github.com/thanhmaitran/ProofTrail/tree/73638c055d76ffaeb54e393a276c62df30c080ae
* https://people.csail.mit.edu/shachari/dl/cav2015.pdf
* https://perso.ens-lyon.fr/denis.kuperberg/CR18/hkc.pdf

The last two are background on invariant search and equivalence. This
implementation uses explicit reachable closure and synchronized products.
The external source tree and Git blob checks are in evidence/provenance.log
and upstream-tree.json. Local hashes are integrity checks only.
