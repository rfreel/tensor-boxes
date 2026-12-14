# v0.1.0 checks

The [original inventory](../provenance/original/Proof%20Discovery%20File%20Manifest.txt)
listed 18 files. All 18 delivery digests matched. The inventory itself,
Tensor-Language-Escape.zip, Descent-Discovery.zip and Five.lean bring
the source count to 22. Five.lean matched the member of Descent-Discovery.zip
byte for byte. The 19 ZIPs passed CRC checks. The repository stores unpacked
contents and the two standalone files that add distinct content. Two outer
directory names were removed as recorded in sources.json. Shell entry points
are executable. File hashes refer to content. Git does not preserve ZIP
timestamps, empty directories or archive compression.

- [Proof replay](proof-replay.txt) covers the existing theorem and solution
  exports plus an independent build and module check of Five.lean.
- [Recovery test](recovery-test.txt) comes from a disposable clone of the
  tooling commit. A deliberately altered source triggered failure. Reverting
  restored the exact Git tree. An existing experiment refused an overwrite.
- Historical failed goals, rejected examples and challenge placeholders
  remain in their original directories. A whole-tree Lean build is not an
  acceptance check. Multiple packages reuse the same Lean module names.
- The full generator runs, original comparator suites, Bend toolchain,
  third-party packages and complete linter suite were not rerun for this
  consolidation. Original release notes describe their own dependencies.
- Local hashes and tags support change detection. They provide no signature
  or third-party timestamp. Keep a separate copy of the release.
