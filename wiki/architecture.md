---
title: Architecture
description: How Python search, rational boxes, and Lean proofs relate
---

# Architecture

These are parallel research packages, not stages of a single executable. In a package with a certificate compiler, Python searches a supplied rule language and Lean checks the emitted obligations.

```mermaid
flowchart LR
  U[Fixed problem and input] --> P[Python candidate search]
  P --> C[Candidate or witness]
  C --> L[Lean proposition and proof]
  L --> R[Replay]
```
<!-- Sources: descent/strategy/README.md:9, descent/strategy/README.md:13, descent/strategy/README.md:17 -->

| Component | What to inspect |
|---|---|
| Rational tensors | A port has a space, dimension and variance. Contraction checks matching spaces with opposite variance. [core/tensor/zwicky.py](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/core/tensor/zwicky.py#L1-L7), [core/tensor/zwicky.py](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/core/tensor/zwicky.py#L50-L54) |
| Language escape | Fixed divisors can miss composite terms. A symbolic divisor finds some missed terms, but the search operates in a supplied grammar and settles no open minimum. [discovery/escape/README.md](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/discovery/escape/README.md#L3-L8), [discovery/escape/README.md](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/discovery/escape/README.md#L37-L50) |
| Descent | The search fits scale, successor and ranking data; Lean checks universal obligations. The five examples are known cases, not new conjectures. [descent/strategy/README.md](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/descent/strategy/README.md#L5-L17) |

Next: [Verification](./verification.md).
