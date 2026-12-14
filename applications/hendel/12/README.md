# Square orders in the all-one pattern sequences

**Result.** Theorem `Runs.hendel12` in SquareProof.lean proves both directions
of Russell Jay Hendel's Conjecture 12 as stated in arXiv:2505.20547v5,
Section 9, pages 12–15. The formal problem uses Definition 1, Lemmas 9–11
and Table 7. See https://arxiv.org/pdf/2505.20547v5.
The source PDF examined has SHA-256
ff582f5d4682d4073394793de9803f023714c66eb62f7e1c3a0d5116605983c2.
The search found no later proof or counterexample. Research priority remains
unverified. This is a local proof and has no OpenAI endorsement.

## The statement

For each nonnegative integer n let s(n) be the parity of the number of
overlapping copies of m consecutive ones in its base-two expansion. A square
of order k is a contiguous word of length 2k with identical halves. Positions
start at zero. The order is the length of a half, irrespective of any smaller
period of the word. Fix m at least 3. Write B = 2^m and H = B/2.

For positive k there is such a square exactly when one of the following holds.

1. k < H.
2. k = B+1, or k = B+1−2^i for some 1 ≤ i ≤ m.
3. k = 2^i for some i ≥ m−1.

The second row of Table 7 consists of a string of j ones, m−1−j zeros,
then one final one. Its value is (2^j−1)2^(m−j)+1, so i = m−j.
The first row gives B+1. The i=m endpoint is order 1, also in the first
family. The formal proof does not import the paper's witness arguments.

## Why no other order is possible

Call n a cut when s(n−1) differs from s(n). A square starting at b copies
cuts at n to n+k and conversely whenever b < n < b+k. The strict inequalities
matter. In particular, the central cut need not have a partner.

Partition into length-B blocks with prefix q, and let r count the trailing
ones in q. The internal cuts occur at offsets B−2^i for
0 ≤ i ≤ min(r,m−1). To see this, group the m-bit suffixes by the number
of leading ones. When that number grows by one beyond the matching
threshold, another overlapping occurrence is completed. The block starts
with s(q). Solution.lean proves this cut rule by induction on suffix depth.
The imported proofs come from the earlier Conjecture 8 project.

Consequences used in Markers.lean and Exclude.lean follow.

* Every odd cut is at −1 modulo B, and every such position is a cut.
  Call these positions markers. Every other cut is either at a block
  boundary or at −2^i modulo B for 1 ≤ i ≤ m−1.
* An even-prefix block has no internal cut except its marker. An odd-prefix
  block always has another cut one place before its marker. These latter
  cuts occur at −2 modulo 2B. A cut at a block boundary is not guaranteed.

**H < k < B.** The order H+1 already belongs to family 2. Otherwise the
interior of the square contains a marker. If it lies strictly in the first
half, its copy forces B to divide k−1 or k+2^i−1 for some 0 ≤ i < m.
The only possibility in range is k = B+1−2^i with i positive. If it lies
strictly in the second half, the same reasoning backwards forces B to
divide k+1 or k+1−2^i, giving k = B−1.

If the marker is central and the prefix is odd, the preceding cut must
copy into the interior of the following even-prefix block before its
marker, which is impossible. For an even prefix, there is a cut either
one step after the center or H+1 steps after it. Indeed, if the boundary
does not change, the next prefix must have at least m trailing ones,
so the next block changes at offset H. Copying this cut backwards runs
into the same obstruction. This explains why H+1 was separated first.

**B+1 < k < 2B−1.** Each half contains a marker. Copying one from the
second half backwards gives k < B+H, since B divides k+1 or k+1−2^i.
Copying the other forward then requires a multiple of B strictly between
B and 2B. No such order works.

**Odd k ≥ 2B−1.** At k = 2B−1, if the first half contains a cut at −2
modulo 2B strictly inside, its copy must be an odd marker, forcing B to
divide k−1, impossible. Otherwise b is −2 or −1 modulo 2B. The marker
in the next even-prefix block copies to offset B−2 of another even-prefix
block, again impossible. For k > 2B both halves contain a cut at −2 modulo
2B strictly inside. Their odd partners force B to divide both k−1 and
k+1. This would make B divide 2.

**Even k ≥ B.** For k > B, a marker in the first half copies to another
odd marker. Thus B divides k. In particular k ≥ 2B and k/2 is even.
Sampling just the even positions gives a square of order k/2 in the same
sequence because s(2n) = s(n). Strong induction down to B proves that
the original k was a power of two. Order B itself is a power of two.

## Construction of every listed order

Witness.lean proves the following constructions.

* The full zero run of length B proved in ExactProof.lean supplies all
  positive orders through H.
* For 1 ≤ i < m select r with i−1 trailing ones and s(r)=0. Such prefixes
  are constructed in Runs.reachable. Block 2r starts with B−1 zeros and
  ends in one. Block 2r+1 starts with B−2^i zeros followed by a one.
  The suffix of the first block starting at offset 2^i−1 equals the prefix
  of the next block of length B+1−2^i.
* Starting at B gives a square of order B+1. Each half consists of B−2
  zeros, a one, and two zeros.
* At position 2B−1 the next two H-symbol words agree even as words of
  state pairs (parity, trailing ones capped at m−1). At the initial
  positions both counts saturate. At later positions the lower m−1 digits
  agree and contain a zero. Both words have zero parity throughout.
  Equal state pairs remain equal after appending the same bit. Replacing
  every position n by its two children 2n and 2n+1 doubles both start
  and order while preserving state equality. This supplies every power
  of two from H upwards. Equality of parity alone would not justify this
  induction.

## Formal boundary

WindowSpec.lean independently defines the digit by checking each m-bit
window, shifting one bit even after a hit. WindowProof.lean proves equivalence
to the recurrence in Spec.lean. SquareChallenge.lean is the type-only
challenge template. Its one intentional placeholder is absent from the
solution and its dependency closure. The target and inherited sources were
hashed before implementing the new proof. There are no definition holes
in comparator.json. Standard permitted axioms are propext, Quot.sound and
Classical.choice. No Mathlib or native_decide is needed.

The proof establishes the set of square orders. It does not classify
distinct square words, which is Conjecture 13. It also does not assume
correctness of the Python solver. The capped state and recursive doubling
rule used by that solver are proved directly in Lean.

## Reproduction and audit

Use Lean 4.36.0, Python 3.10 or later and a Linux host with functioning
bubblewrap. On a fresh copy, run ./replay.sh for the stock comparator,
source checks and experiments. For a short kernel-only check use

    leanchecker --silent --from-export theorem.ndjson

That short check checks the exported proof, without binding it to source.
The comparator does the additional statement comparison. export.sh rebuilds
the targeted export. Audit.lean prints axiom dependencies. target.sha256
covers the statement, inherited foundational files and configuration.
contents.sha256 covers all shipped files except itself. The hashes are
local integrity checks, not independently signed time stamps.

This follows the public challenge/solution approach at
https://github.com/openai/math/tree/main/lean/ComparatorChallenges using the
integrated Lean comparator. The configuration names Runs.hendel12 and
allows propext, Quot.sound and Classical.choice. Each test log records
separate Lean default, Lean paranoid, lean4lean, nanoda, con-leche and
con-ron checks. These share the exported proof. They do not constitute six
independent reviews of the translation of the source paper.

On this host Lake's built-in loopback setup had previously failed with
a NETLINK_ROUTE permission error. Each captured comparator run used a
fresh project under isolated.sh with separate network and process namespaces,
read-only source and writable .lake cache. The inner Lake sandbox was
disabled, which explains the warning in the logs. This is different from
the stock per-command sandbox. Only use that fallback with trusted material.
The project proof contains no custom axioms, unfinished terms or native_decide.
negative.sh intentionally changes a disposable copy of the solution to a
weaker theorem and then separately replaces its proof with a placeholder.
Both copies build. The comparator rejects the changed statement and the
unpermitted axiom, respectively. See evidence/negative.log.

## Recursive box experiment

boxes.py uses the earlier symbolic Box engine and typed tensor contraction.
The parity bit is represented by identity or swap matrices. An appended
one completes one window exactly when the tail is saturated, composing
the state with a swap in that case. An appended zero resets the tail.
The quotient machine is discovered before checking square orders.

At depth d a state's block contains all of its d-bit continuations in
lexicographic order. Compose the two successor blocks to double its length.
Any adjacent pair of states in a row is either a pair of siblings or the
rightmost and leftmost children of an adjacent parent pair. Starting with
siblings of reachable states and closing under that rule gives all adjacent
pairs at all depths. Leading zeroes leave the initial state fixed. As a
result a row represents the beginning of the actual infinite sequence.

For an order cap K choose a block width W that is a power of two at least
2K. Every candidate square fits in two neighboring blocks. Conversely every
neighbor pair in the closure occurs, so testing the concatenations has no
sampling cutoff in the starting position. Bitwise intersections compare
all possible starts. Only after discovery does expected() construct the
published list, directly from the binary spellings in the paper.

The columns of evidence/boxes.log give m, K, number of states, number of
adjacent pairs, W, number of accepted orders, accepted orders at or above
H, and elapsed seconds. For m from 3 through 10 the cap was 4B, giving
8,160 (m,k) tests. Two fresh random seeds checked 400 finite prefixes,
372,736 individual digits and 200,388 candidate square starts against direct
overlapping string scans and slice equality. These supplement the proof.
The verification of the Python implementation is empirical.
