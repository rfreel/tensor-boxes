#!/bin/bash
# Linux x64. Requires lean and leanc 4.36.0, clang 14+, curl, tar and sha256sum.
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.36.0,'
mkdir -p local
cd local
curl -fsSL https://github.com/bendlang/bend/releases/download/v2.0.41/bend-2.0.41-linux-x64.tar.gz -o archive.tgz
echo 'dd76436bd4f9fca944ca3a9afe5c4bfeb1d0049ec82186f174da470ffb73e25b  archive.tgz' | sha256sum -c -
tar xzf archive.tgz
cp bend/bend2/bendtt.lean .
echo '3e9b678d00a754fc6f4281584e470f7c677093b03eccfc244085afdee8e020a6  bendtt.lean' | sha256sum -c -
lean -c bendtt.c bendtt.lean
leanc -O3 -DNDEBUG bendtt.c -o bendtt
export BENDTT="$PWD/bendtt" BEND_NO_TELEMETRY=1 PATH="$PWD/bend/bin:$PATH"
cd ..
bash verify.sh
