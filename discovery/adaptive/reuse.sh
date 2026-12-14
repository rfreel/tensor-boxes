#!/bin/bash
set -eu
./isolated.sh comparator --paranoid --challenge-from-export challenge.ndjson --solution-from-export solution.ndjson
