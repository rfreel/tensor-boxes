#!/usr/bin/env bash
# Rebuild error paths on pinned source. Keep the original release immutable.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?fresh absolute path}
[[ "$out" == /* ]]
stock=$(lean --print-prefix)
mkdir "$out"
cd "$out"
mkdir bin
ln -s "$stock/lib" lib
for exe in lean leanexport leanchecker leanchecker-paranoid con-ron con-leche; do
  cp "$stock/bin/$exe" bin/
done
fetch() {
  git init -q "$1"
  git -C "$1" remote add origin "https://github.com/$2"
  git -C "$1" fetch -q --depth=1 origin "$3"
  git -C "$1" checkout -q --detach FETCH_HEAD
  test "$(git -C "$1" rev-parse HEAD)" = "$3"
  git -C "$1" apply "$here/$1.patch"
}
fetch nanoda ammkrn/nanoda_lib 4c544ed4099c8227f07d5de77ad1e69fb0740a27
fetch lean4lean Kha/lean4lean 456abe5015fc8f54ea595561fc39523d7733c93f
(cd nanoda && cargo build --locked --release)
(cd lean4lean && lake build lean4lean && git diff --exit-code -- lake-manifest.json)
cp nanoda/target/release/nanoda_bin lean4lean/.lake/build/bin/lean4lean bin/
sha256sum bin/*
