# Owner-approved development snapshots

For rfreel/tensor-boxes, the owner can approve a local development release of
a specific open PR build, including one they authored. The output is a ZIP
with source.tar, the original frozen-ci.zip and DEVELOPMENT.json. It carries
no publication authority. It creates no tag, GitHub Release, merge, signature
or entry in lean/proved. Do not distribute it as independently verified.
All 15 existing gates and the separate promotion process stay in force.

Use a trusted checkout of this tool, Python 3.10+, Git and GitHub CLI with
read access to the PR and Actions artifacts. Run from the repository root.
Fetch the open PR merge object and its base. For example, for PR 4 run

    git fetch origin main refs/pull/4/merge
    python3 -IB tools/development/package.py 4 53025606034

Check the displayed candidate, including merge SHA, attempt and artifact
digest. The owner posts the printed /approve-development line as a standalone
conversation comment on that PR. This is separate from a GitHub review.
Copy the numeric ID at the end of the comment permalink and run

    python3 -IB tools/development/package.py 4 53025606034 --comment COMMENT_ID

The command rechecks the PR, run, artifact metadata and owner comment before
creating a new file. It refuses to overwrite an existing snapshot. A different
merge, run, attempt or artifact requires a new approval. Missing or expired
evidence stops packaging. Revoking a comment cannot recall existing copies.
The comment is an online approval record, not an offline signature. Check
its live contents before relying on it.

The frozen workflow covers the v1 target only. Files in the source archive,
including nonlinear development proofs, do not gain verified status by
inclusion. The pinned workflow digest requires separate review on workflow
changes. This tool reads GitHub state and uses the local Git object database.
It never runs candidate scripts. It assumes a trusted local Git configuration.

To run regression controls against a downloaded artifact with the matching
merge object available locally, use

    python3 -IB tools/development/test_package.py PATH_TO_ARTIFACT_ZIP

Test comments are synthetic. Tests issue no approvals or releases.
