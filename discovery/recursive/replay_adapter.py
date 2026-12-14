"""Ensure hard-wired string-literal reduction dependencies precede kernel conversion.
Only wraps the decision reduction. No changes to inputs, statements, witnesses or solver."""
from pathlib import Path

base=Path('Answers.lean')
s=base.read_text()
Path('original.txt').write_text(s)
header="""
def beforeDecision (_ : List Char → String) (_ : Nat → Char) (p : Prop) [Decidable p] : Bool :=
  decide p
theorem discharge (p : Prop) [Decidable p]
    (h : beforeDecision String.ofList Char.ofNat p = true) : p := of_decide_eq_true h
"""
s=s.replace('namespace M0',header+'\nnamespace M0').replace('by decide +kernel','by apply discharge; decide +kernel')
base.write_text(s)
