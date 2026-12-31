# How many bits of a box can a future action reveal?

This development experiment implements one family of [objective B](../../tensor/v1/Goals.lean).
The existing [solver](../../core/quotient/symbolic.py) already distinguishes states by their
entire future behavior. Here the encoder, sensor and actions stay as binary masks even
when the number of different behaviors rules out a table.

The [general affine checker](affine/README.md) connects the four certificate
checks to `fromProbes`. It proves that an accepted certificate exists exactly
at the least binary width, including when competing encoders are nonlinear.
The [pinned replay record](affine/RESULTS.md) separates Lean proofs from
finite comparisons with Python and from the frozen bundle workflow.

For a unit rotation, [the cyclic sensor theorem](cyclic/README.md) computes
the exact width by polynomial GCD and tests which hidden parities are
recoverable. See the [Lean and native C results](cyclic/RESULTS.md).

## The shortest counterexample

Take the [six original configurations](../../core/quotient/demo.py). Both
`(keep, none)` and `(swap, none)` show the zero matrix. Reset the second setting
to `both`. Now one shows identity and one shows swap. These even have the same
matrix rank. Merging the two initial states loses a distinction the user can recover.

| What the observer can see | No actions | Reset allowed |
|---|---:|---:|
| Full output matrix | 5 | 6 |
| Just its rank | 3 | 3 |
| Just its unit-distance log-rank score, with zero assigned score zero | 2 | 2 |

The cells count behavior classes. Both 5 and 6 classes cost three fixed-width
bits. Tracking only the bit count would miss this change too.

## Which matrix to measure

For each pair of legal states put a 1 in K exactly when their **full outputs**
agree after every finite action word, including the empty word. Start with
equality of current outputs. Delete a 1 when any command takes the pair to
a deleted position. A deletion at round t has a distinguishing word of length
at most t. At the fixed point surviving pairs agree forever by induction.
[agreement.py](agreement.py) implements this test for finite transition tables.

Order the states by their surviving classes. K has one square block of ones per
class and zeros elsewhere. One representative per class selects an identity
minor. Every other row repeats a representative. Thus the rational rank r of K
equals the minimum number of labels. An exact representation must separate
any pair with a distinguishing word. Conversely, a class determines the output
and the next class for every command.

At two sites one unit apart, the log-rank measurement of K is ln(r). In bits
this is log2(r). The exact fixed-width cost is `(r - 1).bit_length()` for a
nonempty domain. This uses the two-site formula as a calibration. There is no
probability law, physical distance or assumption that an arbitrary tensor's
score measures its memory cost. This reduction does not require a general
tensor measure, a choice of primes or a conjecture about a hidden definition.

## Use the function

Run in this directory with Python 3.10 or newer. This example has no packages
to install. It reads the XOR of opposite bits on a 120-bit ring.

```python
from machine import Machine
from observable import minimize
from verify_code import verify

n = 120
turn = tuple(1 << ((i + 1) % n) for i in range(n))
raw = Machine(n, (1 | (1 << 60),), (turn,))
code = minimize(raw)
print(verify(raw, code))                  # 60 retained bits
label = code.encode(1)
print(code.machine.read(label))           # 1
label = code.machine.step(label, 0)
print(code.machine.read(label))           # 0
```

Each row selects bits by a mask. XOR them together and flip the result when
bit n of the mask is set. Each output row supplies one bit, low bit first.
All coordinates update simultaneously. For existing binary decision diagrams
use `source, code = minimize_box(box, output_roots, action_roots)` from
[observable.py](observable.py). The adapter checks each whole diagram against
its proposed row. Only unmasked binary cubes, nonempty lists of integer bit
outputs, and total affine commands are in scope. The demo first checks that
the tensor sensor takes exactly the two values identity and swap, then uses a
lossless bit for those two values. Keep the original solver for general boxes.

## Why the small machine suffices

A present output bit is a parity of input bits plus a constant. Substituting
one command yields another parity plus a constant. Retain independent parity
rows and substitute every command into every retained row. Substitution on
linear parts respects XOR, so dependent rows add no new directions. At most
n rows survive. Constants cancel when comparing two states but must be kept
in the executable readout and updates. The two ranks play different roles.
The span dimension k over GF(2) counts bits. The rank of K over the rationals
is 2^k on this full cube.

[verify_code.py](verify_code.py) checks the following evidence without calling
the minimizer.

1. The encoded readout agrees now and encoding commutes with each action.
   Induction gives agreement for every word.
2. Each unit label has a supplied preimage. XOR gives every label.
3. For each retained bit a specific word and output coordinate recover it,
   up to the reading on zero. Hence no different labels can be merged.

Zero and the unit inputs determine affine maps because subtracting the value
on zero gives every column. That test alone would accept AND as constant zero.
The diagram check visits both branches and checks skipped variables as well.
The checker expects ordinary immutable data in a trusted Python runtime. It
does not sandbox hostile Python programs.

## Results and reproduction

```bash
bash run.sh
timeout 120s python3 -B exhaustive.py
# With the repo's pinned Lean and REBUILT as in tensor/v1/ci.sh
bash replay.sh
```

| Sensor on the same 120-bit left rotation | Minimum bits | Original solver under the 20,000-node test cap |
|---|---:|---|
| Constant one | 0 | 1 class |
| Product of swaps at indices divisible by three | 3 | 2, 4, then 8 classes |
| Bit 0 XOR bit 60 | 60 | UNKNOWN at cap |
| Bit 0 | 120 | UNKNOWN at cap |

For the original sensor, XOR every third bit in each of the three residue
classes. Rotate those three answers. For the opposite-pair sensor retain
`x[i] XOR x[i+60]` for 0 ≤ i < 60. One turn rotates those answers. At the
wrap, the two XOR inputs exchange places. Every 60-bit answer is possible by
setting the second half to zero. The next 60 readings, including the present
one, expose every retained bit. A single-bit sensor instead exposes the whole
ring. The cap is experimental. These are state counts, with no runtime claim.

The [plan](PLAN.md) fixes the primary tests. The 48 seeded machines passed
all 43,680 ordered state-pair comparisons. The three recursive wave examples
gave 4 classes at 4, 16 and 256 raw states, checked against the separate
simulator. All 23 negative controls were rejected. As an additional check,
[exhaustive.py](exhaustive.py) covers all 32,768 two-bit systems with one
affine output and two ordered affine commands using explicit truth vectors.

[Behavior.lean](Behavior.lean) proves a sufficient condition for the existing
B predicate and instantiates it for the three nonconstant rotations above.
It proves injection into any exact alternative for the three- and sixty-bit
cases. The proofs concern the mathematical machines. The Python tests match
their row formulas. The general Python implementation and its resource costs
have no Lean proof.

The local replay of seven named declarations passed six checker invocations
on the intact export and rejected the repository's corrupted control in each.
Axioms reported for the concrete results were within propext and Quot.sound.
These checkers share some code. The repository workflow checks the frozen
bundle separately and does not run this experiment. The local original CI
reached EACCES, then the nested sandbox denied NETLINK_ROUTE during the first
strict comparison. Neither local comparison completed. Independent approval
and sealed custody remain UNKNOWN. No promotion or change to the trusted
inputs. Draft history is in [the experiment log](ledger/observations.jsonl).
