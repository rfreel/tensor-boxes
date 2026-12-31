# How much of a nonlinear state must survive?

Two states can share memory exactly when no future command sequence can
tell them apart, including the empty sequence. For a nonempty deterministic
machine, let N count the distinct future behaviors across **all** starts.
The smallest fixed-width memory is **ceil(log₂ N)** bits. One behavior
takes zero bits. An infinite number of behaviors rules out every finite
width even when individual observations are binary.

Here ATG is used for exact factorization through observation contexts.
A context is a word of commands followed by a sensor reading. Intersect
the equality relations of all contexts. Adding a second sensor takes the
intersection of the two behavioral relations (`meet`). This is the usual
Moore machine behavioral quotient. No additive cost assumption is needed.

* `factors` tests whether a given code preserves every context. A code
  that keeps extra distinctions may still lack a well-defined update.
  `stable` characterizes safe merges by containment in an output-preserving
  relation closed under every command. Behavioral equality itself has both
  properties, so its classes support an online update.
* `lower` forces separate labels for distinguishable states even for
  arbitrary encoders with access to the whole future word at readout.
  `boundary` proves that a cover by at most 2^d behavioral representatives
  is necessary and sufficient at width d, including for infinite state
  spaces. Decode to a representative, take one step, then re-encode.
  Unused binary labels are totalized with an arbitrary start.
* `xorBoundary` states when a given linear encoder has exactly the required
  fibers. Equality must be determined by XOR difference and the zero
  class must match its kernel. For example, AND with identity updates
  needs just one bit, but its zero class contains three of four inputs.
  No linear one-bit encoder works. `threeWidth` separately exhibits three
  behaviors requiring two bits.
* For finite exhaustive state and command lists and decidable state and
  output equality, `Discovery.lean` runs the existing certified refinement,
  selects representatives, and builds an encoder and machine. `sharp` and
  `onlineSharp` prove the exact width. `compiled`, `allWords` and `kernel`
  prove readout, updates, every continuation, and exact label equality.

The cost counts persistent state only. It excludes program tables,
workspace and running time. Discovery uses exhaustive lists. General
infinite-state realizability here is a mathematical characterization.
There is no general decision procedure supplied. Stochastic dynamics,
approximation and restricted start distributions are outside the model.

## Reproduce from this directory

Use the repository's pinned Lean 4.36.0 and REBUILT from the frozen
checker build. Supply a fresh absolute directory in OUT.

```bash
set -euo pipefail
bash check.sh "$OUT"
LEAN_PATH="$OUT" "$REBUILT/bin/lean" --run Examples.lean | tee "$OUT/cases.jsonl" | python3 -I pairs.py
```

The first command builds from source, audits the 18 roots in names and
replays the intact export and seven distinct proof corruptions with six
checkers. The second tests actual Lean execution against pair orbits for
all four-state unary binary-output tables. This correspondence test is
empirical. Neither command changes the frozen CI target or grants promotion.
