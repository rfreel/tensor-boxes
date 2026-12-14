# Invariant discovery run

The frozen methods found two known nonhalting proofs and no new resolution. No external challenge submission. The cases were public and labels were visible in repository paths. This was not a blinded experiment.

## Reproduce

Use Lean 4.36.0 and leanchecker on PATH, with LEAN_PATH set to the output of lake env printenv LEAN_PATH in a built Mathlib checkout at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (absolute paths). Run bash replay.sh for Lean proofs and negative control. For the whole experiment use bash rerun.sh with Bend 2.0.41, Node, Python 3 and g++ with C++20. The full Python window sweep can take several minutes. The generated JS is included. SHA256SUMS covers the original archive contents before rerunning. The freeze manifest is a local record, not a timestamp attestation.

## Frozen run

scope and freeze.sha256 describe the tested files. The recovered Lean D.test routine checks explicit finite closure only. It returned the expected results for a safe and unsafe 7-cycle, then none for BMO 3, 4 and Antihydra. No full recursive synthesis pipeline was available in that routine. The added Bend functions compute residue masks, with JS controlling the scan. They do not prove closure. Training was on indices 0 to 127. The sole BMO 3 missing-residue candidate failed at 169. The BMO 4 exclusion of 1 mod 3 survived through 2048 but alone fails induction (x=0,y=3 gives successor x=4). Antihydra's only balance candidate failed at 133.

The separate C++ tape-window search chooses either exterior bit when the head moves. Closure under both gives an inductive overapproximation. Unknown means a possible abstract path reached halt at each tested radius, which need not happen on a real tape. The Python checker recomputed the full sweep using tuples. Windows.lean proves nonhalting for the two explicit machines on a blank two-way tape in our model. audit.py checks conversion back to codes. The model was not formally related to Cryptids. The mutant in replay.sh replaces the first blank transition with a halt. The intentional failed build in negative.log is excluded from the positive proofs.

The tree at https://github.com/google-deepmind/cryptids/tree/b4d84c3c5a9561a5b5eaac611262014a367e8446 has 693 BB6 category memberships and 692 distinct encoded machines. audit.log identifies the duplicate and records the category outcomes. The audit enumerates every matching path and samples paths with and without codes using the upstream commit as seed. No claim about other repositories or private machines.

The 100000-step Antihydra and 100000-start classical Collatz runs are finite checks only. audit.py uses 12-step residue blocks for Antihydra and strips powers of two in batches for Collatz. It also independently reconstructs the masks from the same traces.

## After the freeze

Solution.lean combines the two solved statements from https://www.sharednet.ai/challenges/antihydra. Third and Exact implement a manually derived reflection argument. For problem 4 inspect.py found a periodic affine residual and Fourth proves its four-value invariant by induction. Neither counts as a frozen autonomous solution. No official comparator score. replay.log records Lean builds, axiom reports and leanchecker replay, not an independent implementation of Lean's kernel.

Barrier.noPeriodicSafety (unqualified name noPeriodicSafety) rules out any full arithmetic progression at fixed balance inside a safe transition-closed relation. Halve even strides by advancing, then repeatedly restrict an odd stride to odd inputs to drain the balance. Semi.lean proves noSemi for a relation containing (8,0). Each component starts at one natural pair and permits adding any of its finitely many natural generator pairs repeatedly. A horizontal positive generator would give a forbidden ray. Otherwise the first coordinate is bounded by C times the balance plus C. The orbit escapes any such bound since the first coordinate eventually increases by more than 2C at each step while balance increases by at most two. This rules out a proof class, not the orbit. Prior work includes https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-26-000027 and https://sciscape.io/p/1156364e3dde0329530ba3379075cb022ed9df907366dca74b85e96228248606 . No novelty claim.
