set -eu
export LEAN_PATH=.
lean --version
python3 test.py
for m in Dyad Cover Example; do
  lean -o "$m.olean" "$m.lean"
  leanchecker "$m"
  echo "$m passed replay"
done
if lean Bad.lean >negative.log; then exit 1; fi
grep -Fx 'is false' negative.log
rm Bad.lean
