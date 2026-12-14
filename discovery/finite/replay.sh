set -eu
sha256sum -c freeze.sha256
lean --version
export LEAN_PATH=.:${LEAN_PATH:-}
for m in Spec Model Barrier Semi Windows Third Fourth Exact Solution; do
 lean -o $m.olean $m.lean
 leanchecker "$m"
 echo "$m replay passed"
done
lean Trials.lean | diff trials.log -
sed '/^def M1 /s/some (1,true,1)/none/' Windows.lean >Mutant.lean
if lean Mutant.lean >negative.log 2>&1; then exit 1; fi
grep -Fx 'is false' negative.log
rm Mutant.lean
