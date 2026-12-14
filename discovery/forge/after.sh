set -eu
export LEAN_PATH=.:${LEAN_PATH:-}
python3 repair.py
python3 revised.py inputs Revised
cmp Blind.json Revised.json
python3 auditor.py inputs Revised >FinalBound.lean
for m in Revised FinalBound; do
 timeout 180 lean -o "$m.olean" "$m.lean" > "$m.log" 2>&1
 if grep -E 'sorryAx|native_decide|ofReduceBool' "$m.log"; then exit 1; fi
 timeout 180 leanchecker "$m"
 echo "$m replay passed"
done
