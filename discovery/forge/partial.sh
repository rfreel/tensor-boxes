set -eu
export LEAN_PATH=.:${LEAN_PATH:-}
sha256sum -c freeze.sha256
python3 split.py
for m in Passed Attached; do
 timeout 180 lean -o "$m.olean" "$m.lean" > "$m.log" 2>&1
 if grep -E 'sorryAx|native_decide|ofReduceBool' "$m.log"; then exit 1; fi
 timeout 180 leanchecker "$m"
 echo "$m replay passed"
done
