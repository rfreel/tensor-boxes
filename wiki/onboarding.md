---
title: Onboarding
description: One safe first experiment and the review boundary
---

# Onboarding

First reproduce the [baseline](./getting-started.md). Then copy a frozen experiment into a new work directory:

```sh
git switch -c experiment/next-language
python3 tools/start.py discovery/escape next-language
```

`tools/start.py` checks source content hashes before copying and refuses an existing destination. Copied proof logs refer to the archived run. Rebuild before claiming a new result. [tools/start.py](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/tools/start.py#L18-L47)

Before drafting a proof, freeze the target and allowed assumptions. Search in the experiment area, keep counterexamples, and send a narrow change through independent review. The author does not promote their own proof. [AGENTS.md](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/AGENTS.md#L3-L18)

If you want to browse an older delivery, use an import tag or a detached worktree rather than rewriting the current branch. [docs/versions.md](https://github.com/rfreel/tensor-boxes/blob/0ad524d0c240827d7caaf194cd5524c626216758/docs/versions.md#L3-L21)
