set -eu
export LEAN_PATH=.:${LEAN_PATH:-}
python3 joint.py controls Controls
for m in Core Bridge Controls Link; do
  lean -o "$m.olean" "$m.lean"
  leanchecker "$m"
  echo "$m replayed"
done
