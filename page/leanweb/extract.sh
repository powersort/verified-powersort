#!/bin/sh
# Make the Lean panels of the page again (page/generated/) from the Lean project; then run ../build.py.
# usage: ./extract.sh      needs elan; entropy/ needs Mathlib (see the README of the project)
set -e
cd "$(dirname "$0")"; HERE=$(pwd); ROOT=$(cd ../.. && pwd); mkdir -p json
lake build subverso-extract-mod Powersort
for m in Power Tree Policy Invariant Main Sort Powerloop; do lake exe subverso-extract-mod Powersort.$m json/$m.json; done
BIN=$(find "$HERE/.lake" -name subverso-extract-mod -type f | head -1)
(cd "$ROOT/entropy" && lake build PowersortEntropy && lake env "$BIN" PowersortEntropy "$HERE/json/Entropy.json")
python3 tools/gen.py
