# Administrator boundary

The job named Tensor-Contract v1 checks mechanical evidence. It cannot approve a promotion. A protected base, an independent reviewer and separate custody are required. A workflow in a PR can be edited by its author. Running that workflow alone cannot guarantee enforcement.

## Main branch

Install rules.json as an additional active repository ruleset on main. Preserve existing rules. Check the integration ID against GitHub Actions on the target repository and require the named status from that app, fresh non-author approval after a push, stale approval dismissal and zero bypass actors. The ruleset does not grant permissions. If the plan does not support enforcement, leave status UNKNOWN. A GitHub administrator can install a new ruleset once using the authenticated command below.

    gh api --method POST repos/rfreel/tensor-boxes/rulesets --input tensor/admin/rules.json

Check the returned ID and effective rules on main. Test direct push refusal using a disposable protected branch with the same policy. Do not claim enforcement on the strength of an API request. A status context alone does not authenticate the workflow source. Require independent review of any workflow changes and preferably enforce a trusted required workflow outside this repository. Require a separate reviewed policy migration to alter locked paths.

## Evidence review

Run release.py on a clean verifier outside the drafting session. Only accept a successful GitHub Actions job and digest-verified immutable artifact directly from the expected repository, workflow source, commit, run and attempt. The administrator must verify that the candidate tree matches the reviewed revision, including GitHub merge commits, and obtain authors from trusted records. Never accept the branch's copy of this verifier or solver-supplied receipts.

An external administrator maintains /etc/tensor-boxes/v1.json. It and its parent directory must be root-owned and protected against other writers. Fields are revision (full Git SHA), run and attempt (decimal strings), mechanical_sha256 (hex digest of mechanical.json), authors (all drafting identities), review and custody (each has principal and key, an Ed25519 public key without comment). Verify identities against real separate accounts. The reviewer must actually inspect the exact result. The custodian must have independently retained the sealed inputs and original evidence, verified the run and ensured the solver did not control evaluation. Never backdate custody. Previously disclosed cases can only support regression claims.

The signature payload is the entire administrator file recoded by Python json.dumps with sort_keys=True and separators=(',',':') followed by one newline. Each authorized signer checks the payload and signs with ssh-keygen -Y sign using their own key and namespace tensor-v1-review or tensor-v1-custody. Keep private keys off runners. Deliver review.sig and custody.sig outside the PR.

    python3 -I release.py /verified/evidence /verified/signatures

Missing, mismatched or replayed signatures must fail. The output verifies these two attestations for that exact evidence only. Never infer a new mathematical discovery, sealed benchmark status or permission to write lean/proved from this regression suite. Preserve all Frame C promotion checks. Test keys in test_release.py sign only an unrelated unit-test message.
