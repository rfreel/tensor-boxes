---
title: Getting started
description: Reproduce the baseline and run a focused proof replay
---

# Getting started

Clone with Git history and tags. Run these commands from the repository root with Python 3.10 or newer:

```sh
git clone https://github.com/rfreel/tensor-boxes.git
cd tensor-boxes
python3 tools/check.py
```

For the archived proof replay, put Lean 4.36.0 and `leanchecker` on PATH, then run `python3 tools/check.py --proofs`. For just the five digit-sum results, run `(cd descent/strategy && bash replay.sh)`.

| Check | What it does |
|---|---|
| Fast baseline | Checks Git integrity, import tags, and the baseline file inventory. [tools/check.py](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/tools/check.py#L28-L54) |
| Archived proofs | Replays 15 existing exports and builds/checks Five.lean. It does not rebuild all projects or match every historical proof to its source question. [README.md](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/README.md#L25-L43) |
| Focused digit-sum replay | Checks five known cases with a self-contained Lean file. [descent/strategy/README.md](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/descent/strategy/README.md#L1-L7) |

Next: [Verification](./verification.md).
