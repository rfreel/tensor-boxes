set -eu
export LEAN_PATH=.
lean --version
python3 Bind.py
for m in Kernel Lift; do lean -o "$m.olean" "$m.lean"; leanchecker "$m"; done
for i in 101 103 106 107 111; do
 python3 synth.py T$i.input T$i
 for m in T$i A$i; do
   lean -o "$m.olean" "$m.lean"
   leanchecker "$m"
   echo "$m replayed"
 done
done
