#!/bin/bash
# Diagnostic output is advisory. Publication cannot accept existing receipts.
set -euo pipefail
h=$(cd "$(dirname "$0")" && pwd)
cd "$h/.."
id=$1
mode=$2
out=$(realpath "$3")
mkdir "$out"
sha256sum -c "lean/challenges/$id/target.sha256" >"$out/freeze.log"
lean --version | grep -F 'version 4.36.0,' >>"$out/freeze.log"
check_log(){
  grep -Fx 'challenge write probe EACCES' "$1"
  grep -Fx 'Your solution is okay!' "$1"
  for k in 'Lean paranoid' lean4lean nanoda con-leche con-ron 'Lean default'; do
    grep -Fx "$k kernel accepts the solution" "$1"
  done
}
for step in negative pass1 pass2 export; do
 d=$(mktemp -d)
 python3 -I -c 'import sys,runpy;sys.path.insert(0,sys.argv[1]);sys.argv=sys.argv[1:];runpy.run_module("prepare",run_name="__main__")' "$h" "$id" "$d"
 (
  cd "$d"
  case "$step" in
   negative) "$h/negative.sh" "$mode" "$out" >"$out/negative.log" 2>&1 ;;
   pass*) "$h/compare.sh" "$mode" >"$out/$step.log" 2>&1; check_log "$out/$step.log" ;;
   export) "$h/export.sh" "$mode" "$out" >"$out/export.log" 2>&1; check_log "$out/replay.log" ;;
  esac
 )
 rm -rf -- "$d"
done
printf '%s\n' "$mode" >"$out/mode.log"
