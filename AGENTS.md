# Frame C operating rules

* Treat factory/ as untrusted. Never import or trust its generated outputs in lean/. Python proposes definitions and witnesses only. Lean checks everything from scratch.
* Freeze a minimal self-contained challenge and comparator before any search. Audit truncation, missing distinctness and vacuity. Never weaken a challenge. Record a retraction in LEDGER.md and open a new version if flawed. For a false claim, prove its negation as ledger/refutations/<id>_disprove.lean.
* Append every failed grammar, held-out counterexample and false-control failure to ledger/observations.jsonl before retrying. Never edit or delete an observation. Rebuild the summaries as needed.
* Stop after ten proof-drafting passes per conjecture. Freeze the smallest known obstruction, append it to the ledger and escalate to human review.
* The draft author or drafting session must never promote its proof. Use an independent reviewer and a clean checkout. Never bypass the EACCES probe, negative.sh or any checker. A green build alone is UNVERIFIED.
* Never rewrite a proved package. Use harness/promote.sh for publication. Preserve previous project snapshots and release tags.
