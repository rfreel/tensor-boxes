# Rotation specialization of objective B

Frozen against PR 4 at f75e64cb3a2271e14233d51fef22487946249c94.
Prove the positive rank and exact recovery statements on the full GF(2)
cube, n positive, all powers including zero of one unit rotation and
labeled affine readouts. No prior or extra observations. Count fixed bits.
Check the universal polynomial span result in Lean separately from the
paper proof of implementation correspondence. Preserve the original
verifier, workflows, solver limits and promotion rules.

Require zero discrepancies with explicit rotated-row binary elimination
for all 8190 single masks through n=12 and every ordered pair through
n=7. Check the executable probe code with the original verifier on those
families and all labels and states through n=5 for pairs. Include incompatible
records, wrong probes, wrong updates, invalid inputs, constants, repeated
factors, duplicate sensors and the 120-bit controls. Test native packed
word boundaries and larger rings. Retain discrepancies or missing checks.
Timeout 120 s per test/benchmark command, at most ten Lean drafting passes.

Compare C width computation with C packed elimination on the same generated
inputs, one and four sensors, n=32,120,256,512,1024. Include zero, sparse,
dense and dependent cases. Time encoding separately. Seven repetitions,
alternate order, report raw samples and medians. No minimum speed target,
sealed evaluation, general speedup or promotion claim. All data are public
development cases. No fitting or selection.
