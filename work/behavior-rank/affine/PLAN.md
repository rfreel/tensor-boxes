# Affine certificate extension, development plan

Base rfreel/tensor-boxes PR 4 at f59760eb6bd3696075b299c82466719f47847882.
Keep all existing files, targets, tests, tools and promotion rules fixed.
Use only core Lean plus the existing Behavior imports. Limit drafting to
ten passes per conjecture. Count any missing tool or timeout as unresolved.

* Compare a typed Boolean verifier with four full semantic laws on the
  same certificate. Prove both implications, all-word Objective B via
  fromProbes, an injection for arbitrary exact alternatives and the sharp
  binary width bound. Prove existence for every full affine source, with
  actual bounded probe coordinates. Test the converse for arbitrary encodings.
* Compare against unchanged verify, including the exhaustive two-bit family
  from exhaustive.py. Separately exercise zero widths, no commands, constants,
  output selection, command order, length boundary, malformed input and
  deliberate corruption of each check. Keep malformed data outside typed claims.
* Run the original frozen CI and a separate development Lean build, audit
  dependencies and attempt six export replays with corrupted proofs.
  No inference to promotion, complexity, Python equivalence or compiler correctness.
