# Running Tensor-Contract v1

The contract digest remains b95fc46072db4fd2527dc0f7c39c3363d6c888a8e7dbd5764285ad355fd13aa0. The original README describes the archived replay. The wrapper adds two source comparisons, a new namespace boundary and immutable per-run evidence. See ../admin for the remaining trust boundary.

Use the exact Linux toolchain release and checksum in the workflow, Git, Python 3, bubblewrap, Cargo, rustc and the system build tools. Set PATH to the physical Lean bin directory before any elan proxies. Use a fresh absolute output location per attempt.

    bash build-checkers.sh /tmp/checked-tools
    REBUILT=/tmp/checked-tools bash ci.sh /tmp/replay-evidence

The original release supplies Lean, the exporter and both strict comparator runs with all stock kernels. The dedicated mutation replay uses checked-in source patches on the exact upstream revisions. Nanoda propagates failure of the original def_eq predicate before an assertion could panic. Lean4lean reports the existing declaration type exception before its pretty printer touches a missing extension. Its environment constructors use the Lean 4.36 fields. The patches do not change the corruption or give credit for a crash. Preserve all original failure logs.

The initial challenge is retained. Comparison against it failed because Lean reused a generated natural-number matcher under a different name. reference_v2 includes the same Lift.times definition as the frozen digit package to give the generated matcher the same name. All fourteen theorem obligations remain. The fixture has statement holes only on the challenge side. A separately assembled solution supplies the proofs.

The outer sandbox isolates the network, maps the process to a nonzero uid, drops all capabilities, and grants write access only to disposable locations. The stock inner sandbox stays on. EROFS, absence of the target and a writable challenge all fail. Each pass starts with a new project. The raw replay receipt is diagnostic. mechanical.json binds its digest and the two subsequent comparison logs. The final Lean decision for CI alone must refuse promotion.

This suite replays the seven known cases. It cannot validate arbitrary new conjectures. Protect all changes to the verifier, fixtures, workflows, ledger decisions and published packages. A new theorem needs a separate frozen statement and independently authorized promotion. See the root AGENTS.md.
