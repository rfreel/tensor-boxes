#!/bin/bash
set -euo pipefail
sha256sum -c freeze
tmp=$(mktemp -d)
echo "Regenerating in $tmp"
cp *.py T*.input freeze plan train.sh Kernel.lean Lift.lean dev walnut.json "$tmp/"
(
 cd "$tmp"
 export LEAN_PATH=.
 bash train.sh >training.log 2>&1
 python3 combine.py
 lean -o Five.olean Five.lean && leanchecker Five
 python3 runner.py dev 0 >dev.log
 python3 latin.py
 python3 runner.py walnut.json 10 >walnut.log
 python3 runner.py other.json 50 >other.log
 python3 runner.py latin.json 100 >latin.log
 python3 union.py
 for m in Switch SwitchBind; do
   timeout 90 lean -o "$m.olean" "$m.lean" > "$m.log" 2>&1
   timeout 90 leanchecker "$m" >> "$m.log" 2>&1
   echo "$m replayed" >> "$m.log"
 done
 python3 attacks.py >attacks.log
 python3 check.py
 sha256sum -c freeze
)
for file in scores.csv Five.lean *.input *.lean; do cmp "$file" "$tmp/$file"; done
echo 'All generated Lean sources and scores matched'
