# Affine checker replay

The source baseline is f59760eb6bd3696075b299c82466719f47847882. The
experiment uses the original Behavior.lean, core/lean and tensor/v1 inputs.
No changes to the eight Lean files were necessary when moving the build
from 4.37.1 to the repository pin.

## Pinned run

Lean 4.36.0 on Linux x86_64, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9.
The release archive matched SHA-256
`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`.
The affine proof export has SHA-256
`c94dbb2de81deee5f42fc10870bbc6ac996dbd617e7a7de21b644089efdfecbf`.
All 17 requested roots were present. Their axiom reports contain only
propext, Quot.sound and Classical.choice. See [the theorem map](README.md).

The six installed checkers accepted the intact pinned export. Each cleanly
rejected the upstream corruption and one corruption each of sound, sharp,
complete, Packed.verify_iff, Packed.accepted and Masks.exactWidth. All 42
negative runs reported a type mismatch and exited 1. There were no panics,
timeouts or exclusions. A separate audit of all 48 logs confirmed the
expected declaration where the checker names it. Two clean builds generated
byte-identical proof exports. The original three-rotation replay also passed.

The original Python verifier and both Lean decisions agreed in 34,865
paired cases. They accepted 32,797 and rejected 2,068, with no exclusions.
This includes 32,768 compiler outputs, 2,080 one-bit candidates and 17
boundary fixtures. Python separately rejected 11 malformed objects.
The independent exhaustive simulator covered the same two-bit family.
Its counts by width were 8,192 at zero, 6,144 at one and 18,432 at two.
These comparisons leave the implementation and its resource bounds outside
the Lean result.

## Why the earlier run failed

Stock Lean4Lean attempted to print a mismatch using missing environment
extension state. Stock Nanoda asserted definitional equality. The existing
tensor/v1/build-checkers.sh patches both paths to report a type mismatch
and exit 1. The development script now requires those builds, checks the
source revisions, patches and binary copies, and puts them first on PATH.
The original acceptance criteria still require a successful intact replay
and an explicit rejection with no panic.

On the earlier 4.37.1 export
`dc5235aa09710d4ab9322dccb04841667cf90134862685bc25527e4300aeb026`,
the rebuilt Lean4Lean and Nanoda accepted the intact proof and cleanly
rejected all 14 formerly panicking cases. As a separate compatibility test,
4.36.0 con-leche and con-ron declined that newer export and its mutations
due to an unsupported Nat.land definition. This cross-version run failed.
The pinned run rebuilds all proofs from source with the matching toolchain.

## Frozen contract

The local frozen replay passed its six checker pairs, axiom controls and
the EACCES probe. The nested sandbox denied NETLINK_ROUTE in the first
strict comparison. The separate Tensor-Contract v1 workflow is authoritative
for the two strict comparisons on the GitHub test merge. That workflow
checks the trusted bundle only. Independent review and sealed custody
remain separate requirements. No promotion is claimed.
