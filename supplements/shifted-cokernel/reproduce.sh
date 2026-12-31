#!/usr/bin/env bash
set -euo pipefail
lean --version | grep -F 'version 4.37.1,'
export LEAN_PATH=.
for module in ChainBase ChainHeight ChainFamily; do
  echo "lean -j 1 -DwarningAsError=true -o $module.olean $module.lean"
  timeout 180s lean -j 1 -DwarningAsError=true -o "$module.olean" "$module.lean"
  echo "leanchecker -v $module"
  timeout 180s leanchecker -v "$module"
  echo "OK $module"
done
python3 -u check_chain.py
echo "Reproduction finished."
