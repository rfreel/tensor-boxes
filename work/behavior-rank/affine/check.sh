#!/usr/bin/env bash
# Local evidence only. This does not replace tensor/v1/ci.sh.
set -euo pipefail
cd "$(dirname "$0")"
root=$(cd ../../.. && pwd)
unset PYTHONPATH PYTHONHOME PYTHONOPTIMIZE LEAN_PATH LEAN_SRC_PATH
export PYTHONNOUSERSITE=1
rebuilt=$(cd "${REBUILT:?run tensor/v1/build-checkers.sh first}" && pwd)
tools=(lean leanexport leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron)
for tool in "${tools[@]}"; do
    test -x "$rebuilt/bin/$tool" || { echo "missing rebuilt $tool" >&2; exit 1; }
done
export PATH="$rebuilt/bin:/usr/bin:/bin"
for tool in "${tools[@]}"; do
    test "$(command -v "$tool")" = "$rebuilt/bin/$tool"
done
version=$(lean --version)
[[ "$version" == *"version 4.36.0,"*"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]] ||
    { echo "unexpected Lean version: $version" >&2; exit 1; }
for pair in lean4lean:456abe5015fc8f54ea595561fc39523d7733c93f nanoda:4c544ed4099c8227f07d5de77ad1e69fb0740a27; do
    src="$rebuilt/${pair%:*}"
    test "$(git -C "$src" rev-parse HEAD)" = "${pair#*:}"
    git -C "$src" apply --reverse --check "$root/tensor/v1/${pair%:*}.patch"
done
cmp "$rebuilt/bin/lean4lean" "$rebuilt/lean4lean/.lake/build/bin/lean4lean"
cmp "$rebuilt/bin/nanoda_bin" "$rebuilt/nanoda/target/release/nanoda_bin"
(cd "$root/tensor/v1" && sha256sum -c freeze.sha256)
(cd "$root" && sha256sum -c work/behavior-rank/affine/base.sha256)
out=${1:?supply an absolute path to a fresh directory}
[[ "$out" = /* ]]
mkdir "$out"
cp -r "$root"/tensor/v1/{src,build.py,Goals.lean,nano.json,extras,replay.py} "$out/"
cp "$root"/core/lean/{Spec,Solution}.lean ../Behavior.lean ./*.lean names correspondence.py replay_affine.py replay_checks.py "$out/"
cd "$out"
exec > >(tee run.log) 2>&1
echo "$version"
(cd "$rebuilt/bin" && sha256sum "${tools[@]}") | tee tools.sha256
sha256sum *.lean *.py names src/* extras nano.json "$root"/work/behavior-rank/{verify_code,machine,observable,agreement,exhaustive}.py > inputs.sha256
python3 -I build.py
export LEAN_PATH=.
for m in Bundle Goals Spec Solution Behavior AffineCore Counting AffineCheck Complete Packed Boundary Masks; do
    lean -o "$m.olean" "$m.lean"
done
echo 'import Masks' > Audit.lean
sed 's/^/#print axioms /' names >> Audit.lean
lean Audit.lean | tee audit.log
read -ra extras < extras
mapfile -t ns < names
leanexport Masks -- "${ns[@]}" "${extras[@]}" > theorem.ndjson
sha256sum theorem.ndjson | tee export.sha256
python3 -B "$root/work/behavior-rank/exhaustive.py"
python3 -B correspondence.py "$root/work/behavior-rank"
python3 -B replay_affine.py
sha256sum -c export.sha256
sha256sum -c inputs.sha256
(cd "$rebuilt/bin" && sha256sum -c "$out/tools.sha256")
