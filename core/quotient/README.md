# Exact observational quotient for tensor boxes

Run python demo.py with Python 3.10+ and the standard library.
Replay each holdout with python audit.py SEED using the integer in seed1 or seed2.
Use sha256sum -c freeze.sha256 to check the source snapshot. Each run's last line
lists case index, valid states, class counts by depth, unordered pairs,
distinguishable pairs and action edges. Timings vary. The hashes record local
integrity only. The seeds were drawn from OS randomness after the file hashes
were recorded. The generator and checker were written alongside the solver.

## API

    from symbolic import Box
    from zwicky import rows, compose

    b = Box((2, 3))
    sensor = b.tensors([tuple(r.values()) for r in rows], compose)
    reset = (b.x[0], b.const(0))
    answer = b.solve(sensor, [reset])
    label = b.at(answer.classifier, (1, 2))
    print(answer.outputs[label], answer.transitions[label][0])

Each row has a fixed typed tensor signature. b.tensors folds the binary combine
function from left to right. b.row(i, values) gives a diagram indexed by choice i.
b.lift(f, *roots) applies a pure function to the aligned diagram leaves. For
example b.lift(lambda t: t.data[0], sensor) observes a single coordinate.
Use exact immutable values with ordinary reflexive equality and consistent hashes,
one observation type, and only diagrams made by the same box. The code assumes
trusted Python functions, unmodified internals and exact semantic space names.
Equal tensor entries must be interchangeable for every supplied function.

An action is a tuple of simultaneous next-coordinate diagrams in domain order.
All coordinates must be in range throughout the product. The optional valid
diagram is Boolean. Every action must preserve the valid set. Invalid inputs
to the classifier get -1, which must never be used to index outputs.
No actions means static observational equivalence. All valid states count.
For history-dependent dynamics include the needed memory in the finite state.
The user supplies the physics, admissibility and sensors, never the target
partition, number of classes or distinguishing depth.

## Proof of the algorithm

Let D be the valid states. A word acts left to right, including the empty
word. Let P0 group equal observations. Form P(k+1) from the signatures
(Pk(x), (Pk(a(x))) for all actions a), only on D.
At depth zero the relation matches words of length zero. Inductively any
nonempty word of length at most k+1 consists of its first action followed by
at most k more. Thus identical signatures are necessary and sufficient for
agreement on all words of length at most k+1. Each strict round increases
the class count, bounded by |D|. A fixed partition stays fixed forever.
The final relation therefore equals agreement on every finite word.

Outputs and successors are constant on each final class, so the returned
tables define a deterministic quotient. Any exact deterministic abstraction
that merges two states must predict the same output for both after every word.
It can only merge states in the same final class. This proves coarseness and
minimal class count, unique up to relabeling. It says nothing about minimal
circuit size, storage, or a smallest subset of the original coordinates.

The ordered diagram construction respects this proof. A branch is determined
by its coordinate and ordered children. Equal children eliminate a test.
Interning equal leaves and equal branches yields canonical diagrams by
induction on remaining coordinates. lift splits on the earliest active
coordinate and applies its function at terminals. Substitution recursively
replaces each branch by a multiplexer on the corresponding next coordinate.
Its selectors evaluate in the original state, so updates are simultaneous.
Both operations preserve pointwise semantics by induction. Numbering by first
encounter in ascending branch order fixes label permutations. Memoization
skips only repeated subproblems. An unchanged partition has identical labels
and the same root. The signatures in that last pass directly give the edges.

## Independent checks

audit.py computes raw integer matrix products and successor tables explicitly.
For every unordered pair it asks if any path in the pair graph reaches unequal
outputs. Backwards reachability answers this for arbitrary word lengths,
including cycles. The checker also checks full coverage, exclusions, output
types and values, surjectivity and every action edge. Four bad candidates
exercise over-splitting, false merging, bad transitions and bad outputs.
Random tests use 2 to 5 dimensions, 2 or 3 options per dimension, exact 2 by 2
matrices and 0 to 3 actions with two-coordinate lookup rules. Masks, when
present, exclude a pair of choices on frozen coordinates. No case filtering.
These are generated holdouts, not an external benchmark or a machine proof.

## Large case

For 120 binary choices, observe the product of swaps on positions congruent
to 0 modulo 3. The three residue parities rotate under the single action.
The first three outputs recover all three parities. Equal triples predict the
entire sequence, and every triple occurs, hence exactly eight classes.
The solver receives no parity labels. The separate check aggregates prefix
counts by classifier node and independently updated parity, verifies the
bijection, class sizes, outputs and transitions, without sampling full states.

## Limits and sources

No full-product iterator is used by symbolic.py. Runtime depends on the
number of distinct aligned subgraphs and intermediate signatures. Bad
orderings, injective observations or intermediate tensor products can still
force exponential work. A single high-arity lift over all input variables can
also visit every combination. Prefer small local factors. The node limit
raises MemoryError rather than returning a partial answer. It is not a total
memory or time bound. Python recursion depth also limits large charts.
For an arbitrary black-box observer, any unqueried point can change a
constant observation into a separating one on domains of size at least two.
Thus no unrestricted exact sub-enumeration guarantee is possible.

Method context
- https://www.tvandijk.nl/pdf/2016sigref.pdf
- https://www.cs.cmu.edu/~bryant/pubdir/hmc-bdd18.pdf
