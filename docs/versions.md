# Version and recovery guide

The default branch is `main`. This is an import history. Commits represent
archived deliveries, not recovered author edits. Each annotated `import/...`
tag marks the entire tree just after the corresponding package arrived.
For a single package, use the folder in the [index](index.md).
`baseline/imports` marks the complete baseline. `v0.1.0` adds tooling and docs.

## Inspect or recover without overwriting changes

```sh
git status --short
git log --oneline --decorate --graph --all
git tag --list 'import/*'
git log --oneline -- discovery/escape
git worktree add --detach ../tensor-boxes-recovered v0.1.0
```

Inspect the second directory. To develop there, create a new branch with
`git switch -c repair/recovered`. A worktree depends on the original Git
directory. Make an independent clone for a durable backup.

To extract one file without changing the current checkout, pick a new
output filename and run, for example,

```sh
git show import/descent/strategy:descent/strategy/Five.lean > ../Five-recovered.lean
```

## Undo a committed change

Start with a clean worktree. Inspect the exact non-merge commit first.
Replace COMMIT_ID below. A revert adds an inverse commit and retains the
original history. If a conflict blocks the revert, use `git revert --abort`
to abandon that attempt or resolve the conflict before continuing.

```sh
git show --stat COMMIT_ID
git switch -c repair/undo-change
git revert --no-edit COMMIT_ID
python3 tools/check.py
```

## Releases and backups

Use topic branches and small commits. Preserve import tags and earlier
release tags. Increment the patch number for corrections, the minor number
for additional capabilities and the major number for breaking changes.
Before tagging, run the baseline checks and the actual new experiment's
tests. The baseline checks alone cannot validate a change under work/.

```sh
git bundle create ../tensor-boxes-backup.bundle --all
git bundle verify ../tensor-boxes-backup.bundle
git clone ../tensor-boxes-backup.bundle ../tensor-boxes-copy
```

A bundle stores committed history and refs. Uncommitted files, local settings,
untracked outputs and external toolchains need separate handling. No remote
is configured. Review third-party material and rights before publishing.
