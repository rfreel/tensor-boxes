# Adaptive recursive tensor boxes | verified scope

No newly solved open problem is claimed. Four source-listed open minimum
problems yielded four upper bounds, four necessary conditions for outstanding
prime witnesses and zero proofs or disproofs of minimality. A separate
conjecture-labelled identity was verified with a manual semantics bridge.

## What changed

The earlier degree 1 through 3 template is gone. The input type still selects
a mathematical language family. No claim of inventing arbitrary logic.

* engine.py poly eliminates leaf parameters with lexicographic Gröbner bases.
  Each surviving polynomial must reduce to zero under the step and the
  tensor of two independent child ideals. Repeat deletion until stable.
  This can miss useful combinations of deleted equations. Lean proves
  closure for each successful output and all finite trees. Control degrees
  2, 4, 7 and 6 are observed degrees, with no general minimality claim.
  Break loses its initial equation.
* recurrence.py starts at a single equality, pulls it back through the
  update and adjoins the reduced remainder as a new predicate until the
  ideal closes. No supplied auxiliary equations or degree bound. Fuel 24.
  Nonzero initial residual or exhaustion gives no proof. The input expressions
  must be trusted local arithmetic, as SymPy parsing can execute code.
* The other recursive tensor has a unit, a scaling by b and binary
  multiplication. It computes b to the total tick count on an arbitrary tree.
  The search infers quotient rings from factors of b^d - 1, learns the
  vanishing polynomials, uses discrete logarithms to infer forbidden phases
  for k and combines phases. Periods divide 360. Factors are limited by
  the search settings in engine.py, including p at most one million.
  Finite phase sets, exponent tests and arithmetic within discrete log are
  used. No tree traversal, reachable-state training set or bounded simulation
  establishes a theorem. The lower certificate attempt proposes one small
  prime witness per k from modular filters and is explicitly incomplete.
* Degree/Algebra.lean gives a stronger post-freeze audit, with no feedback
  to search. For a selected modulus p and degree d, x^d + (p-1) vanishes
  modulo p on every tree. Every polynomial with powers 0 through d-1
  that vanishes on every tree has all coefficients divisible by p.
  Coefficients in Lean are naturals, covering every residue class.
  Proof by induction eliminates the leading term via f(bx)+(p-b^j mod p)f(x).
  Pairwise coprime differences let the proof cancel each lower multiplier.
  Degree/Answers.lean checks the conditions on all 21 channels in 8 lists.
  Distinct learned degrees are 2, 4, 5, 8, 18, 30. This does not minimize
  the modulus, number of channels, Boolean formula or whole invariant.
  It does not prove completeness of the generator.

## Frozen trial

For every positive n test compositeness of (k b^n+1)/gcd(k+1,b-1).
Both displayed k columns have gcd factor 1. The literal leastK goal
also requires a prime for EVERY smaller positive coefficient.
Full.lean records deliberately retained unsuccessful applications of
the frozen witness checker. Zero marks an absent witness. See evidence/full.log.
An invalid certificate says nothing about the truth of the conjecture.

| b | proposed k | divisors learned | outstanding smaller k | possible prime exponents for smaller k |
|---|---|---|---|---|
|144|59|5,29|1|0 mod 8|
|104|4|3,5|1|0 mod 8|
|174|6|5,7|4|30 of 180 classes|
|92|32|3,31|1|0 mod 4|

See certs.json for every gap. The source already lists covering factors.
The engine input draw.json omits them. Its pair for 174 differs from
the table's 3 and 5. The upper bounds are rediscoveries. Status is
as listed by Wikiversity, not verified worldwide. The direct CRUS
status retrieval failed, recorded in evidence/status.html.

## OEIS draw, every selected entry

This supplementary textual filter has false positives. It does not certify
openness. OE/rec.json is hand transcription. OE/Rec.lean is the unchanged
recurrence generator output. OE/certify.py separates those definitions and
proofs for comparison and adds a hand-written interface only for A047618.

* A047618. The frozen rule shifts three successive entries and adds 8
  to the oldest. The target sum is preserved directly. OE/Answers.lean
  proves the interpretation for every increasing gapless list starting
  at 0 in residues 0,2,5 modulo 8, and proves existence. With zero-based
  indexing the three-term sum plus 1 equals 8(n+1). Equivalent formulas
  were already listed. The manual bridge is not an autonomous solve.
* A270682, A273489, A267681. Closed-form coordinates agree with the
  listed candidate recurrences starting at indices 2, 3 and 1 respectively.
  No automaton-to-recurrence proof. A270682 already links later Lean work.
* A360278. Only the A=1 Lucas formula coordinates against the listed
  scalar recurrence, starting at index 1. No determinant reduction.
* A153367. Both even and odd coordinates for n at least 1 under the
  empirical recurrence. The path-counting model remains unverified.
* A273724, A087445. Text hits on retrospective proof discussions.
* A179902, A295687, A334559. Parity, infinite series and elimination
  game unsupported in their original form. No original-result credit.

## Provenance and limits

External sources determined the claims. We designed the filters and used
drand round 6726531 after freezing, with no reroll. beacon.py validates its
BLS signature using the fetched default-chain key and rejects a wrong round.
This is a local process record without an externally timestamped freeze,
independent administrator or model-training exclusion. Aggregate counts
and table shape were visible before freezing. The full corpus was on disk.
The engine receives numeric tasks or typed recurrence data only.
commit.txt contains the early pre-formatting digests. Ruff reformatted and
sorted imports before the authoritative freeze.sha256. The manifest digest
is 9971702e4030ad40b328eda1839f1200d86478049a1feae199ec08c575fa92a6.
The two hand-audited extensions OE and Degree came later.
audit.py independently re-parses the whole table, checks coverage by
integer arithmetic and the Vandermonde determinant, and rejects 24
certificate mutations. OS-seeded audit of b=92 included, b=50 eligible
outside the cut and b=79 excluded as proven matched the source.
It does not certify status or semantic translation. No independent human
review. No complete ten-linter run. Ruff E9/F and Biome JSON lint ran.

## Replay

Lean 4.36.0 Linux, Python with sympy 1.14, beautifulsoup4 and py_ecc 8,
git, bubblewrap and unprivileged namespaces. Run bash replay.sh in a fresh
copy. For quick kernel replay run leanchecker --silent --from-export
solution.ndjson separately in the root, OE and Degree. Never use the
isolation workaround on untrusted projects. Full.lean is outside the build
on purpose. Challenge stubs use sorry only as statement placeholders.
No solution uses sorry, native_decide or custom axioms. Audit.lean prints
dependencies. Challenge and solution metadata are authored here.

The three projects compare 44, 9 and 8 named statements. Each has two
fresh builds plus a replay of separately exported challenge and solution
files. Logs record all six kernels. Stock built-in sandbox invocation
failed on a read-only mount and NETLINK_ROUTE. These failed attempts are
retained. isolated.sh uses an outer network-isolated read-only project
with writable build directory and disables the comparator's inner sandbox.
The sandbox warning is real. No equivalence to an official OpenAI run or
security audit is claimed. negative.sh tests weakening, admission and a
nonminimal exponent. See evidence/negative.log.

## Sources

* Wikiversity contributors, Sierpinski conjectures, unmodified snapshot
  evidence/source.html, CC BY-SA, history and attribution at
  https://en.wikiversity.org/w/index.php?title=Sierpinski_conjectures&oldid=2573214
* OEIS Foundation and contributors, https://oeis.org/ followed by each
  identifier above. Archive from https://codeload.github.com/oeis/oeisdata/tar.gz/refs/heads/main
  with SHA-256 recorded in commit.txt. The branch is mutable. To rescan the
  original archive place those bytes at /tmp/entries.tgz and run index.py
  then pool.py. Included eligible lists and entry hashes allow rank replay.
* https://github.com/openai/math/tree/main/lean/ComparatorChallenges
* https://api.drand.sh/public/6726531
