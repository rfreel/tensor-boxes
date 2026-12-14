# Exact maximal zero-run lengths in the all-ones pattern sequences

Source: Russell Jay Hendel, arXiv:2505.20547v5 (16 November 2025),
https://arxiv.org/pdf/2505.20547v5, Definition 1, Section 8, Table 6 and
Conjecture 8, printed page 11. The PDF examined had SHA-256
ff582f5d4682d4073394793de9803f023714c66eb62f7e1c3a0d5116605983c2.
The source gives witnesses in Theorem 7 and explicitly asks whether other
lengths are possible. The search did not establish priority. This package
claims a proof of the mathematical statement, not first publication.

## Statement

Write s(n) for the number modulo two of overlapping occurrences of m consecutive
ones in the ordinary binary expansion of n. A zero run is a nonempty interval
of zeros with a one immediately after it and a one immediately before it
unless the interval starts at zero. For each integer m at least 3 put B = 2^m.

The possible lengths are precisely

    {B, B/2, B/2 + 1} union {2^i, B - 2^i | 0 <= i <= m - 2}.

For m = 4 this gives 1, 2, 4, 8, 9, 12, 14, 15 and 16. Maximal means
nonextendible, not just longest. The formal result covers lengths and does
not assert that the source lists every starting position.

## Proof of exclusion

Let r(q) count the trailing ones in q. In the block Bq through Bq+B-1,
the low m bits vary while the prefix q stays fixed. The first value is s(q).
If the m-bit suffix starts with j ones, any new occurrences must end in
those j digits. A suffix containing a zero cannot start a new complete
m-window after that zero. This holds also for j=m, counting the suffix
itself. The number of new occurrences is

    max(0, j + min(r(q),m-1) - m + 1).

As the suffix increases in binary order, j increases from 0 to m in
successive intervals. Once the added count becomes positive, each increase
toggles the value. Set d = min(r(q),m-1). The internal changes occur exactly
at offsets

    B - 2^d, B - 2^(d-1), ..., B - 1.

This is the key compression. No other information about q is needed inside
the block. Runs confined to one block therefore have length B - 2^d,
a power of two no greater than B/4, or a final singleton.

A run crossing into block q takes only the last symbol of its predecessor,
because the final two entries differ in every block. Its length is
1 + B - 2^d. For even q this equals B. For odd q = 2r + 1, block 2r
has just one internal change and ends with the complement of s(r).
Block q starts with s(r) unless appending the last one completed an
m-window. Hence joining requires at least m trailing ones in q, forcing
d = m-1. This gives B/2 + 1. These exhaust all possibilities.

## Proof of attainment

Every pair (trailing-one count, parity) occurs. One can reach either parity
with zero trailing ones using zero or m ones followed by zero. Append the
desired number of ones, choosing the starting parity to compensate for the
known toggles.

* For B - 2^i, 0 <= i <= m-1, take a block with i trailing ones in its
  prefix and initial value zero. For i=0 take block zero. For i>0 the
  preceding even block ends in one because i<m. This includes B/2.
* For 2^i, 0 <= i <= m-2, choose i+1 trailing ones and initial value one.
  The first internal zero interval has exactly the requested length.
* For B/2+1 take r with m-1 trailing ones and s(r)=1. Block 2r ends in
  zero and block 2r+1 begins with B/2 zeros.
* For B the block with prefix 1 starts at zero, changes twice and ends in
  zero. The block with prefix 2 begins with B-1 zeros.

## Machine checking

The main entry is windows/WindowProof.lean, theorem Runs.classification.
Its statement imports the direct sliding-window definition from WindowSpec.
It relates that definition to the distinct trailing-ones recurrence in
Spec.lean. Solution.lean proves the exclusion using an induction on block
depth. ExactProof.lean constructs the existence witnesses. The challenge
templates intentionally contain placeholders. The solution modules import
none of them. No solution uses sorry, native_decide, a custom axiom or Mathlib.

Three frozen targets track the proof development. The root target is the
missing direction. The exact/ target adds the converse. The windows/ target
states the whole equivalence directly in terms of window counts. Duplicated
sources in later projects are byte-identical. Each comparator checks the
theorem type, permitted axioms and kernel acceptance. The allowed axioms are
propext, Quot.sound and Classical.choice. Logs include the negative tests
against a weaker theorem and a missing proof. Each of those builds in Lean
and fails the comparator for the intended reason.

Use Lean 4.36.0. Run ./replay.sh on Linux with working bubblewrap, or use
leanchecker --silent --from-export windows/theorem.ndjson for kernel-only
replay of the final theorem closure. The latter does not check source identity.
The recorded comparator runs used isolated.sh because this host blocks
Lake's own loopback setup. It runs unmodified checkers in an outer bubblewrap
and network namespace with read-only source and writable build cache. Lake's
per-command sandbox was disabled inside that environment, which explains the
warning. This does not reproduce stock sandbox isolation. Only use this
alternative on trusted source. Local hashes are not signed timestamps.

## Experimental check

The reusable solver in symbolic.py receives a parity bit and a trailing-ones
counter capped at m-1. It minimizes their deterministic machine under both
binary inputs. experiment.py assigns a summary to each state and depth.
A depth-d word enumerates every d-bit continuation in binary order. Its
two halves are words from the 0- and 1-successors at the previous depth.
We keep an all-zero length marker, the leading and trailing zero lengths,
and the set of zero lengths bounded by ones on both sides. At a join, the
two facing ends form an internal run only when each child contains a one and
the joined length is positive. This summary is sufficient by concatenation.
End lengths alone would miss closed runs.

For the initial state these words are nested prefixes. A repeated vector of
summaries over all states implies exact future repetition by determinism.
Collecting closed runs plus completed initial runs through that point
therefore covers the whole infinite word. The root's incomplete suffix is
never counted. The program compares its discovery with the formula only
after the cycle is found. Termination of this experimental search is observed
for the cases tested. The Lean proof is independent of this computation.

For the calibration m=2, assign sign +1 to zero and -1 to one. If A and C
are the signed sums for incoming even parity with trailing counts 0 and 1,
one level maps (A,C) to (A+C,A-C). Two levels double both entries.
Starting at (1,1), depth 4096 thus gives a signed sum of 2^2048.
The implementation measured this by counting ones and doing 16,384 block
merges, four per depth, over a conceptual word of length 2^4096. The timing
is local and excludes interpreter startup. This is structured exponential
input compression, not a general complexity class separation.

Run python experiment.py SEED with either seed in evidence/test*.log.
Two post-freeze generated samples compared 200 finite words against literal
overlapping binary-string scans, totaling 1,093,554 symbols. These are internal
tests. The Python program and its performance have no Lean correctness claim.
