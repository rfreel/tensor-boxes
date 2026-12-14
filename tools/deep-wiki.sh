#!/bin/sh
# Load the pinned, unmodified Microsoft plugin for one Copilot CLI session.
set -eu

commit=97ff865966d669c47be27703977f30df64d3533b
source=https://github.com/microsoft/skills.git
path=.github/plugins/deep-wiki

command -v copilot >/dev/null || {
    echo 'GitHub Copilot CLI is required: https://github.com/github/copilot-cli' >&2
    exit 127
}
root=$(git rev-parse --show-toplevel)
tmp=$(mktemp -d /tmp/tensor-deep-wiki.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

git -C "$tmp" init --quiet upstream
git -C "$tmp/upstream" fetch --quiet --depth=1 "$source" "$commit"
test "$(git -C "$tmp/upstream" rev-parse FETCH_HEAD)" = "$commit"
git -C "$tmp/upstream" archive -o "$tmp/plugin.tar" "$commit" "$path"
tar -xf "$tmp/plugin.tar" -C "$tmp"
git -C "$tmp/upstream" show "$commit:LICENSE" > "$tmp/$path/LICENSE"

cd "$root"
copilot --plugin-dir "$tmp/$path" "$@"
