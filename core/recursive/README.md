# Recursive tensor quotients

This implementation discovers the minimum number of deterministic states needed
for each public tensor interface. It also discovers the smallest summary of
each subtree's initial state that suffices to initialize the whole-world
quotient for any exterior. These are different questions.

## Run

Python 3.10+ with the standard library. From this directory, run

    python verify.py 135054220782724385802553378720737336214
    python verify.py 234825655484999612898258752803509632033

Use another integer for fresh cases. Compare stdout with run1.log and run2.log
on the original interpreter. The first line includes a digest of the generated
worlds. The last line sums the intervening world records. Files frozen.sha256
cover both the solver and the checker before the two random seed draws.
Run sha256sum -c frozen.sha256 for local integrity. This is not an external
timestamp or signature.

    from models import compile_tree, wave
    tree = compile_tree(wave(7))
    state = tree.encode([0] * tree.width, compact=True)
    outputs, transitions = tree.q.outputs, tree.q.transitions
    del tree
    for command in (1, 0, 1, 1):
        print(outputs[state].data)
        state = transitions[state][command]
    print(outputs[state].data)

This loop needs only the quotient tables and one state ID. The raw state and
all child machines can be dropped after initialization for root-only queries.
To inspect or independently drive an open child, keep its open state. A root
label generally cannot reconstruct discarded details.

## Model

The input is a finite rooted binary tree with disjoint leaves. Each region
has a finite input alphabet, a public Moore output observed before the step,
and deterministic total transitions. All valid states count, regardless of
reachability from any particular start. A parent reads both child outputs
and its own command, dispatches one command to each child, and updates
both simultaneously. It may use any pure function of the two outputs for
its own sensor. This supports feedback with a tick of delay. No private
child data, algebraic loops, shared mutable leaves or hidden scheduler.
Additional memory must be represented in the state.

- symbolic.py and zwicky.py are the unchanged earlier decision diagram engine
  and exact tensor implementation. An open leaf can have multiple coordinates.
- regions.leaf(box, observation, actions, valid) minimizes a symbolic leaf.
  Use one Box per local model, with pure operations and exact immutable values
  of consistent type. Each action specifies all next coordinates.
- regions.join(left, right, commands, observe, route, allow) builds the parent
  on the two child class IDs. Commands are zero-based integers. route(a,l,r)
  returns a pair of child commands. Optional allow(l,r) is a Boolean mask.
  Masks must be invariant under actions. Define callbacks on all input pairs.
  Empty regions are rejected. An invalid classification returns -1. Never use
  it as a Python index. Region.step rejects negative IDs.
- regions.contextualize(root) computes the optional smaller initialization
  labels. Call it once on the finished tree. Region.encode(raw) gives an open
  label. Region.encode(raw, True) gives a contextual label. Only at the root
  are these interchangeable. Contextual children need not have autonomous
  update functions. Do not send contextual IDs to child step methods.
- models.py implements the tested JSON family. Each leaf option contains a
  2 by 2 integer matrix in row-major order and each of two commands specifies
  a next-option array. Internal sensors expose right times left, its upper
  right entry modulo two encoded as identity/swap, or the left matrix.
  A routing table uses index 4a + 2(l00 mod 2) + (r00 mod 2). Its two-bit
  result supplies the left command in the high bit and the right in the low.
  Use trusted well-formed data. The Python API is not an untrusted parser.

## Why the result is minimal

Write h for public output, F_a for a simultaneous step and F_w for a word of
commands. Define x ~ y iff h(F_w x) = h(F_w y) for every finite word w,
including the empty word. This is the coarsest equivalence preserving outputs
and closed under every action. The empty word ensures output equality, and
prefixing an action proves closure. Conversely, closure followed by output
equality proves agreement for every word by induction.

Local discovery starts by grouping equal outputs. At round k+1 a signature
contains the previous class and the previous classes of all successors in
command order. Induction on k proves equality exactly for words of length at
most k. Every strict refinement adds a class. Finiteness gives termination,
and the stable result is ~. An exact deterministic model must separate any
pair distinguished by a word. Thus the class count is minimal. The ordered
diagrams implement pointwise operations by taking the earliest active test
and recursively processing its branches. Substitution is simultaneous via
multiplexers. Equal subgraphs share nodes. First-seen labeling in branch order
makes an unchanged partition reuse the same root.

Now assume child maps qL and qR preserve outputs and commute with their steps.
Let p(x,y) = (qL(x),qR(y)). Because sensors, admissibility and dispatch depend
only on public outputs, both the raw and quotient pairs receive exactly the
same commands. Hence p F_a = G_a p, where G is the step on child IDs.
Their outputs agree. Induction gives the same statement for every word.
Every admissible pair of IDs has representatives because leaves are disjoint
and admissibility is constant on fibers. Two raw parent states have identical
traces iff their images have identical traces. Minimizing the product of
child quotients therefore gives exactly the full parent's minimum. Structural
induction from the leaves proves this at every node. Merely taking the product
without re-minimization would generally retain redundant distinctions.

For contextual initialization, extend the root classifier by a distinct invalid
marker. Two states of a subtree are interchangeable iff every fixed assignment
outside it yields the same extended root label. Start with identity on root
classes. At each parent form a matrix of parent contextual labels indexed by
open child classes. Invalid pairs receive the invalid marker. Equal rows
mean equal left contributions for every right sibling and every higher
exterior, by the parent induction hypothesis. Unequal rows supply a sibling
and, by the same hypothesis, a distinguishing exterior. Columns prove the
right-child case. An all-invalid signature propagates the invalid marker.
Any independently computed child message that collapsed unequal rows would
fail on that exterior. Equal rows and columns can be replaced by representatives
without changing any entry. This proves minimality for separate child messages
and correctness of compact initialization. It assumes no side information.
It does not imply minimum combined storage or autonomous contextual dynamics.

## Checks and evidence

The production solver never iterates over the full raw world. It may examine
every pair of child classes, especially in the contextual pass. If all states
are distinguishable this may be as expensive as full enumeration. There is
no universal subexponential bound.

full.py runs under a separate isolated Python process with only the standard
library. It never receives quotient data. It flattens raw models to instructions,
multiplies matrices using scalar formulas, evaluates all sensors, distributes
commands and updates each raw leaf. For every region it enumerates the entire
raw domain and builds the pair graph backwards from unequal outputs. A marked
pair has a distinguishing word. An unmarked pair has no such word because
all predecessors have been exhausted. This includes cycles and arbitrarily
long delays. verify.py checks bijective partition agreement, every output,
every edge and contextual equality for all fixed exterior assignments.
Agreement of initial classification and every edge proves agreement for all
future words in each tested model, without sampling words.

Two post-freeze OS random seeds produced 512 worlds, each with 2 to 5 leaves
and 2 to 4 options per leaf. No exclusions or retries. The generator and both
implementations were authored together. This is an internal generated holdout.
The random family uses no masks. Fixed tests cover mask rejection and one
valid restriction. Five corruptions test changed commands, changed sensors,
corrupt child messages, corrupt composition and behavior-preserving over-splitting.
The proof above is mathematical. The Python implementation has no formal
kernel verification.

Across both runs, all 3,072 regions including roots agreed on 41,295 local
states, 82,590 labeled edges and 1,317,185 unordered pairs. The 512 roots
account for 26,218 states, 52,436 edges and 1,202,514 pairs. Counts across
regions include overlapping subtrees. 480 roots compressed. 366 roots needed
future observations. 716 regions admitted strictly smaller contextual labels.

## Large feedback example

Each of 128 leaves has a visible and a delayed bit (v,h). Command a sends
(v,h) to (h,v XOR a). Identity and swap encode the visible bit. Matrix
composition takes XOR. At a join let p be the XOR of both visible bits.
The left command is a XOR p and the right command is p. The XOR of the two
commands is a, so the XOR aggregates (V,H) again obey (H,V XOR a). This
proves the same rule at every level. All four pairs occur. The current and
next outputs recover V and H, proving that fewer than four classes cannot
suffice. The solver gets matrices, maps and wiring, never the aggregate rule.

verify.py checks this induction on all 255 compiled regions, every one of
2,032 child-class combinations and 2,040 transition edges. It also compares
two fresh 1,024-step raw simulator runs with quotient-only stepping. The
2^256 raw states were not enumerated. This example is structured by design.

Background on decision diagrams and symbolic refinement
https://www.tvandijk.nl/pdf/2016sigref.pdf
https://www.cs.cmu.edu/~bryant/pubdir/hmc-bdd18.pdf
