#!/usr/bin/env bash
# Retain the original command line. Recheck all active modules, including S3.
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
exec python3 -I "$src/verify_lean.py"
