# Separate administrator review for the nonlinear CI addition

This is an inert migration proposal for PR #4 at a13466b6bd9ad85f4e17acf6616f63880e419e27.
Merging this document would not install the workflow. The current trusted
guard rejects ordinary changes under .github. Keep that guard and every
existing job, step, protected path, timeout, role and comparator intact.

## Review before activation

1. Review the candidate, all 43 pinned inputs and the proposed diff independently.
   The base workflow SHA-256 is
   1f269e151fce96b4773a204d2b011d81f60cdfb15c855ec8f73bb3e29937b520.
   Use git apply --check on nonlinear.patch in a disposable checkout.
   The single insertion follows the frozen suite and precedes unconditional
   evidence upload. A missing file or changed source must fail. Confirm that
   substituting an exit-zero check.sh fails before it executes.
2. An administrator must arrange a separately authorized policy migration
   on a tree containing the reviewed inputs. Installing on main without
   PR #4's files will fail. If no trusted migration route exists, leave it
   pending. Do not add an exemption, bypass a rule or accept this proposal's
   own check run as proof of activation.
3. Verify effective branch protections and required status origin as described
   in tensor/admin/README.md. Obtain a fresh protected run on the installed
   revision. Require successful completion including artifact upload. Check
   the exact workflow, repository, merge tree, run, attempt and artifact digest
   independently. This is an additional regression check on fixed inputs.
   A future input change requires fresh review and pinning.

## External attestation

The v1 target remains unchanged. Its release verifier signs off on that
target only. The added step writes a separate nonlinear evidence manifest
and binding.sha256 alongside the unchanged mechanical.json. On an independent
clean verifier compare nonlinear/revision to the trusted revision, run and
attempt. Check the complete inventory of regular files, reject extra or
missing files and symlinks, and recompute both manifests from that inventory.
Verify the reviewed pins, 18 proof roots, axiom audit, six intact acceptances,
42 clean rejections and 4096 distinct correspondence records. Rebuild
independently. An artifact from a failed run carries no authority.

For joint review, the administrator should also include the verified
artifact SHA-256 and binding.sha256 file digest in the externally maintained
policy payload signed by both parties. The v1 verifier signs the full payload
but does not interpret those additional fields. Each signer must verify
them independently. Use tensor/admin/README.md for separate principals,
key namespaces, external signature delivery and offline release.py.
Never change the two false mechanical gate values to claim signatures.

Public cases are regression evidence. For a new sealed evaluation, arrange
custody before disclosure, freeze the task and split, and let the independent
custodian retain original inputs and evidence outside the author's control.
No public CI rerun establishes historical custody. No promotion requested.
