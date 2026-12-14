---
title: Verification
description: Separate baseline integrity, proof replay, and promotion
---

# Verification

A green baseline check does not promote a mathematical result. Keep these verdicts separate:

| Check | What its pass means |
|---|---|
| Baseline integrity | Archived sources and tags match the locked import. [tools/check.py](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/tools/check.py#L28-L54) |
| Proof replay | The checker accepts the replayed claim under its recorded assumptions. It does not on its own prove statement fidelity or novelty. [docs/checks.md](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/docs/checks.md#L12-L23) |
| Promotion | The recorded proposition and polarity require evidence, and all required gates must pass. Missing evidence leaves the claim unpromoted. [tensor/v1/src/Gate.lean](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/tensor/v1/src/Gate.lean#L11-L46) |

The trusted base's guard rejects protected paths, including all `AGENTS.md` files and workflow changes. Generated documentation has no acceptance authority. [tensor/v1/guard.py](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/tensor/v1/guard.py#L18-L45) · [AGENTS.md](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/AGENTS.md#L3-L9)

A useful review control is a successful development replay with custody missing: the replay result may be reported, but promotion is denied by the contract.
