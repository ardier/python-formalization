#!/bin/sh
# Inside the model's sandbox: elaborate one Lean file against the built library at /model/lean.
# usage: pf-check.sh Row.lean
set -eu
f=${1:?file}
LEAN_PATH=/model/lean/.lake/build/lib/lean exec timeout -k 5 600 /toolchain/bin/lean -M8000 "$f" 2>&1 | head -c 1000000
