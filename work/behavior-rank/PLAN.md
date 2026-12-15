# Frozen development experiment for objective B

Baseline rfreel/tensor-boxes 0ad524d0c240827d7caaf194cd5524c626216758.
Keep the archived engines, gates, challenges, workflows and promotion state unchanged.
This public development check grants no credit on sealed evaluation.

**Claim to prove.** For a deterministic machine on the entire binary cube,
where each output bit and each next bit of each command is affine over GF(2),
the span of the linear parts of all future output bits gives a minimum exact
fixed-width code. Actions are total, deterministic and simultaneous. Include
the empty word and every finite word. Return an executable readout and update,
a right inverse, and a future output probe per retained bit. Surjectivity and
both directions of the kernel equality in tensor/v1/Goals.lean B are mandatory.
The count is about possible states, without source probabilities or priors.
Reject nonlinear or masked inputs in the affine path. The ordinary solver is
the reference for finite cases. Its equalities use exact outputs. Any binary
recoding of those outputs must be injective on the range.

**Independent checks and budget.** Use the original six configurations of
core/quotient/demo.py with its reset. Materialize the all-word agreement
matrix by pair search and compare its rational rank with the number of
classes in Box.solve. Compare a deliberately lossy observation based on the
output matrix rank. Check core/recursive/models.py wave depths 0 through 2
against the standalone full simulator. Compare the 120-bit rotation example
to its existing symbolic solver. Include a second 120-bit rotation where
the observed output is bit 0 XOR bit 60. Require a compact transition rule,
no list of quotient states. The exact lower bound is the number of independent
antipodal pair parities. Test a rotated single bit, constant sensor, affine
offsets, dependent outputs, and two commands that do not commute.

Generate 8 complete small cases at each width 1 through 6 using Python
Random seeded by the base SHA as a hexadecimal integer. Draw 1–3 output
bits then 0–3 commands, followed by uniform affine row masks including the
bias bit. Keep all cases, including duplicate behavior and empty actions.
Explicitly enumerate their entire state sets. Compare every pair against
a separately derived behavioral partition, including the equality matrix
rank, outputs, transitions and representability of every code. Hold no
claim of independence from previously known examples or deployment speedup.

Cap the symbolic baseline at 20,000 diagram nodes on each large input, and
the compact solver at the input width in independent rows. No retuning
on misses. Bound each Python experiment process to 120 seconds, and Lean
drafting to ten passes. Report any timeout, disagreement, abstention or
incomplete reference as UNKNOWN unless a direct counterexample refutes a claim.
Mutate readouts, basis, word probes, transitions and right inverses. Try an
AND that agrees with zero at zero and every unit input. Verify a correct
control survives. The independent checker must check the entire diagrams
or all inputs. No acceptance by score, rank count, sample or import alone.

Lean target in this experiment: prove the implication from exact output and
step commutation, surjectivity and a separating set of finite output probes
to the unchanged Objectives.B. Instantiate it on the three-parity rotation
of forty blocks with an explicit encoder and decoder. State separately
what the code and artifact do not prove. Run the original CI entry point and
preserve any missing external review or isolation as UNKNOWN.
