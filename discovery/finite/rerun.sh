set -eu
sha256sum -c freeze.sha256
bend Scan.bend --verdict
bend Scan.bend -o check.mjs
cmp check.mjs scan.mjs
python3 generate.py >prefix.log
node discover.mjs >scan.log
g++ -O3 -std=c++20 bb.cpp -o bb
./bb <machines >bb.log
python3 verifybb.py >verifybb.log
python3 makebb.py
python3 audit.py >audit.log
python3 inspect.py >inspect.log
bash replay.sh
