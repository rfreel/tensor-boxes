# Recurrence invariant discovery in Lean 4

The earlier explicit finite-closure routine returned unknown on both controls. This upgrade adds a separate Python synthesis and Lean proof-emission path for three recurrence grammars. It does not call Bend or require the earlier project. No case ID is an input to search. The generator receives a list of numeric recurrence and target parameters. Its proof templates were developed with knowledge of the controls. No general invention of new proof strategies is claimed.

## Evidence

| Dataset | Safety for every n | Counterexample | Rejected proof | No proposal |
|---|---:|---:|---:|---:|
| Known controls | 2 | 0 | 0 | 0 |
| Frozen lowbit | 2 | 0 | 0 | 10 |
| Frozen branch | 1 | 11 | 0 | 0 |
| Frozen quadratic | 6 | 4 | 2 | 0 |
| Frozen total | 9 | 15 | 2 | 10 |
| Same inputs after repair | 11 | 15 | 0 | 10 |

One counterexample holds at the initial state. A hit never counts as invariant discovery. The controls are excluded from the totals. All unknowns are in the lowbit family. A missing proof supplies no evidence that the target is reachable.

The 36 cases are synthetic, fresh instances of known grammars generated from one OS random draw after the manifest was committed in chat. They test transfer across new inputs. There was no independent administrator and no withheld family. No inference about open problems or external benchmark performance follows. The private randomness source cannot be externally attested. Test distribution, bounds and exclusion of duplicates and development cases are in draw.py, dev and protocol. The recorded seed reproduces the inputs without another draw.

## Controls and proof strategy

Link.lean checks the published problem 3 and 4 signatures against the generated Controls.lean theorems. The public statements are at https://www.sharednet.ai/challenges/antihydra . These controls have known solutions.

* For problem 3 the search found that a(i) + a(j) + 1 cannot be a power of two with positive exponent. It used anchor 0 and one backward step. When a target is reached, its predecessor is odd and must equal the target minus 3. Adding a(0) and 1 would then reproduce the forbidden power. The generated induction moves the two indices together. Core.lean reuses elementary valuation lemmas from the earlier proof and adds an argument for an arbitrary positive multiple of four. Bridge.lean connects them to Mathlib. The inward induction, level matching, permitted backward depth and proof skeleton are supplied. The engine searches candidate coefficients, offsets and anchors and falsifies trials before emitting a proof. Only equal primitive coefficients are supported by the emitter. This is constrained template synthesis.
* For problem 4 the engine searched coprime coefficients and learned that 5 a(n) minus 3 times 2^n lies in {-6, 3, 6, 7}. Lean checks initialization, induction and exclusion of the target. No periodicity assumption is needed.
* In fresh case 14 the same code discovered that 8 a(n) minus 3 times 3^n lies in {-19, -17, -11, 7, 61}. This proves the orbit avoids multiples of three. Case 9 used anchor 1 and no backward step. The quadratic cases use finite closure on residues, for which multiplication respects congruence.

## Run

Use Lean 4.36.0, leanchecker, Python 3, GNU coreutils and Bash. Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 must be built. Set LEAN_PATH to the absolute paths from lake env printenv LEAN_PATH in that checkout. From this extracted directory run the following.

~~~sh
sha256sum -c SHA256SUMS
bash verify.sh
~~~

verify.sh expects the original batch to contain errors. It preserves the failures and mechanically separates whole passing theorems. Treat run.sh alone as an experiment that returns a nonzero status. The accepted frozen files are Passed.lean and Attached.lean. The latter applies each proof to an independently encoded concrete Nat.rec orbit. Checked.lean performs the analogous check for the controls. The two failures in Blind.lean are cases 28 and 32. Bound.lean is the full proposed binding file. Neither file is an accepted proof module. To run the repaired version on another JSON array use the following after building Bridge.

~~~sh
python3 revised.py inputs New
python3 auditor.py inputs New >NewBound.lean
export LEAN_PATH=.:$LEAN_PATH
lean -o New.olean New.lean && leanchecker New
lean -o NewBound.olean NewBound.lean && leanchecker NewBound
~~~

Use a fresh module name. JSON layouts follow. Values are natural numbers. Use draw.py for the supported parameter ranges. A candidate counts only after successful compilation, axiom inspection and replay. Inputs are trusted local numeric data, not a hardened public API.

* ["bit", start, h, d, t] advances x by 2^(v2(x)+h) minus d. The target is x+t=4^k.
* ["branch", start, m, b, r, u, v, t] uses floor(x/m)+b^n+u for multiples of m. Otherwise it uses floor(max(x-r,0)/m)+b^n minus v with natural subtraction. The target is residue t modulo m.
* ["poly", start, A, B, C, m, t] advances to A x² + B x + C. The target is residue t modulo m.

## Audit and limits

The original manifest digest is 08ac13b16cc39228aa9898e91353b8694c963e4bf02279f3a26ee750265b0a72. run.log, partial.log and module logs record results. score.py verifies the accepted theorem bodies are unchanged. The independent Python evaluator checks for contradictory traces and first-hit indices. Lean checks all accepted results, including infinite-horizon claims. leanchecker replays Lean kernel declarations. It is not a separately implemented proof assistant. No official challenge submission or external comparator run. Only standard Lean axioms occur in the accepted theorem audits. Generated proofs can issue nonfatal linter warnings.

attack.py alters the relational offset, an affine residual, the target proposition and input metadata. The corresponding negative tests must fail. The two original singleton failures arose because rewriting could close a goal early and a single equality was treated as a disjunction. repair.py changes proof emission generically. after.sh requires identical candidate JSON. Revised.lean and FinalBound.lean are the repaired proofs. This repair was evaluated on already seen data, so the original score stands.

The manifest and chained hashes detect changes against a trusted copy. They provide no third-party time attestation. Prior context on learning invariants from traces and limits of representation classes can be found at https://arxiv.org/abs/2003.07959 and https://arxiv.org/abs/1701.02162 . No implementation from those papers is claimed.
