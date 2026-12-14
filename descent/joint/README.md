# Joint discovery for variable substitutions

Start with scores.csv, then F300.input, F300.json, F300.lean, B300.lean, Kernel.lean and Necessity.lean. The new engine is Python with Lean 4.36.0 verification, no Mathlib for the substitution proofs. joint.py accepts a substitution task or delegates the earlier recurrence JSON format to the prior repaired engine in recurrence.py. No Bend dependency. The two earlier recurrence controls are separate regression tests.

## What is proved

Fix a finite table raw[r][s][x] with rule r, child position s in base b and letter x. Every rule fixes root 0 in column 0. At level l the letter at index n is obtained by recursively evaluating its parent at level l+1 and index floor(n/b), then applying column n mod b of rule σ(l). The letter at zero is 0. The observed word applies obs to these letters. An overlap at n of period p>0 means all p+1 comparisons between positions n+j and n+j+p agree for 0 ≤ j ≤ p.

F files prove globalSafety for every infinite σ, level, starting position and positive period. B files reconstruct the table with a different encoder and apply the proof to that input. B files also check that the quotient preserves the observable. N files prove the negation by specifying a stream, start and period. A length-five test alone earns no proof credit.

## Search and trust

1. Refine observation classes until all digit transitions respect the partition. The independent checker computes indistinguishability by deleting state pairs. Lean requires transition compatibility and output preservation, not optimality.
2. Enumerate color partitions on the resulting quotient. A coloring can merge states that the observable distinguishes. Equality of observable values must imply equality in the initial coloring.
3. For each rule and coloring, collect possible directed color pairs at each phase. Internal neighbors share a parent. At the seam, include every pair of parents to stay sound. This overapproximation can lose true results.
4. For each nonzero period residue t, vertices are (phase, color). Merge vertices along edges possible both at phase i and at i+t. Reject if the vertices (i,x) and (i+t,x) merge. The resulting component labels certify a contradiction since the labels along a hypothetical overlap would be constant while the endpoints must differ.
5. For every remaining coloring, rule and digit search for a successor coloring such that agreement of child colors forces agreement of the new parent colors. Remove colorings without all required successors to a fixed point. Serialize the reachable part of this graph. On a multiple of b, sampling every b-th comparison gives an overlap of period p/b under the chosen successor. Strong induction closes all branches.

The quotient is computed first. Color, obstruction and descent compatibility are solved together. The arithmetic reduction p to p/b, the overlap predicate, finite search grammar and inductive proof are supplied. The system discovers the finite descent relation, not arbitrary mathematical strategies. Limits include width 2 through 10, at most 24 input letters and 7 quotient states. Python is untrusted for the theorem. The input translation, audit and selection process are empirical. leanchecker replays the kernel, not an independently implemented logic.

## Results and selection

The original manifest digest is d214740ce924463dbd6acdb22b21b168688f6046fa103d4e3d9654343f99b790. The only new-mode training case was binary Thue-Morse. The primary test drew 24 pairs once from a new 256-bit OS seed after publishing the digest. Each pair specifies an infinite directive family. The four sampling distributions were known at design time. It is a local experiment without a third-party timestamp or externally blinded administration.

| Suite | Safety proofs by frozen code | Later Lean refutations | Unknown |
|---|---:|---:|---:|
| Primary 0–23 | 16 | 8 | 0 |
| Published checks 100–112 including training control | 4 | 4 | 5 |
| Ordered pairs 113–116 | 4 | 0 | 0 |
| Reset 200–215 | 4 | 12 | 0 |
| Intersecting lines 300–315 | 16 | 0 | 0 |

The frozen primary output was 16 passes and 8 unknowns. A separate post-test witness emitter turned the eight traces into Lean disproofs. The 24 primary tables reduce to 21 after reachable minimization, output-preserving renaming and exchanging rule order. Of those 21, 13 have positive proofs. This deduplication does not test general equivalence of families. All primary successes used one coloring. See records for raw results.

After freezing, further input families were designed to challenge the method. No engine changes were made. The ordered and reset successes had multiple coloring tables but only one partition on reachable states. The intersecting-lines suite remedies this weakness. Each of its 16 cases uses all ten raw states, five projected states and two different partitions on reachable states. The labels come from two coordinates on the union of y=x and y=−x modulo three. The individual rules are noninjective. The cases test one new structural idea with 16 sign choices. Do not pool this targeted suite with the independent primary draw or treat the choices as unrelated discoveries.

In F300, assignment 0 groups states by the first coordinate, assignment 1 by the second. Rule 0 descends to assignment 0 and rule 1 to assignment 1. The separately written Necessity.lean proves that no one-index certificate of the specified type can work on this input, even with an arbitrary quotient and arbitrary color type. Any such certificate would force two observed classes together and create an edge loop contradicting the phase labels. Combined with the generated proof, this establishes a minimum of two coloring functions for this certificate format only. It does not show the mathematical statement lacks a different proof. Five deliberate changes to separate certificate fields were rejected.

## External checks

The generalized Thue-Morse sweep uses b=2..4, alphabet size m=2..5, including the training control. Known overlap avoidance holds exactly when b ≤ m. The missed positive cases are (2,3), (2,5), (3,4), (3,5) and (4,5). The example at Sage word_generators.py line 2008 is the inner table only, with identity observation. It does not represent a claim about Sage's full composed word. Other literal tables there are binary, nonuniform, or not endomorphisms. The three nonbinary example widths 13, 17 and 18 from arXiv 1006.1273 exceed the frozen limit.

* https://arxiv.org/abs/1102.3698
* https://arxiv.org/pdf/1306.6784 (section 3)
* https://arxiv.org/pdf/1006.1273 (download SHA-256 f08df5d2b65294cd66de4a1a326d8c97e5affdd05d047b7ce786bb7542062df0)
* https://raw.githubusercontent.com/sagemath/sage/develop/src/sage/combinat/words/word_generators.py (download SHA-256 e293f97aff3c0d70700e31fdc20277d6aac331948c28a2444c42d0873fed9181)

## Reproduction

Use Bash, GNU utilities, Python 3.12 with assertions enabled and Lean plus leanchecker on PATH. Work in the extracted directory. Run sha256sum -c SHA256SUMS before rebuilding. Run bash reproduce.sh to create a clean temporary directory, regenerate inputs, synthesize certificates, replay the proofs, rerun negative tests and compare the results. bash replay.sh checks just the positive and refutation modules plus the necessity theorem. Zero-length .replay files record silent output on success. The scripts check exit status separately. Hashes are local integrity records.

For the optional original recurrence controls, use Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with LEAN_PATH set to its built environment, then bash regression.sh. The new mode does not import those proofs.

For a new trusted local input like F300.input use python3 joint.py F300.input New in a clean directory with the engine sources. Build Kernel.lean first and set LEAN_PATH=. before compiling New.lean. A null New.json means unknown. Use fresh output names and never rely on a pre-existing Lean file. Require successful compilation and replay, not just a proposal.
