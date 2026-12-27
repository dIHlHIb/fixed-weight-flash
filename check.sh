#!/bin/sh
set -eu
CDPATH=''
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
node check.js
python3 -B independent.py
python3 -B shorter.py
exec sh lean/build.sh
