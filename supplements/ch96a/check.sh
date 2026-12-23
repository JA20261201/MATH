#!/usr/bin/env bash
# Run with Bash, Git, elan and Python 3.9+ from a checkout of this repository.
# The pinned upstream build needs network access and the Mathlib cache.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
repo=https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar.git
rev=8e45dce68bef02c196f1c9ee8a7b311cd7a301df
toolchain=leanprover/lean4:v4.36.0

for command in git elan python3; do
    command -v "$command" >/dev/null || { echo "Missing $command" >&2; exit 1; }
done
for file in verify_lean.py lean/{CHBase,CHPower,CHFiniteTransfer}.lean supplements/ch96a/Finite.lean; do
    [[ -r "$root/$file" ]] || { echo "Missing $file" >&2; exit 1; }
done

tmp=$(mktemp -d "${TMPDIR:-/tmp}/ch96a.XXXXXXXX")
tmp=$(cd -- "$tmp" && pwd -P)
trap 'rm -rf -- "$tmp"' EXIT
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
git init -q "$tmp/upstream"
cd "$tmp/upstream"
git fetch --depth 1 --no-tags "$repo" "$rev"
git checkout --detach FETCH_HEAD
[[ $(git rev-parse HEAD) == "$rev" ]] || { echo 'Unexpected upstream revision' >&2; exit 1; }
[[ $(<lean-toolchain) == "$toolchain" ]] || { echo 'Unexpected lean-toolchain' >&2; exit 1; }

elan toolchain install "$toolchain"
version=$(elan run "$toolchain" lean --version)
echo "$version"
[[ $version == 'Lean (version 4.36.0,'* ]] || { echo 'Expected Lean 4.36.0' >&2; exit 1; }

# Keep the checked-in lake-manifest.json and build only the proved entry point.
elan run "$toolchain" lake exe cache get
elan run "$toolchain" lake build Solution
elan run "$toolchain" lake env bash -s -- "$root" "$tmp/local" <<'CHECK'
set -euo pipefail
root=$1
work=$2
mkdir "$work"
cp "$root"/lean/{CHBase,CHPower,CHFiniteTransfer}.lean "$root/supplements/ch96a/Finite.lean" "$work/"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_SRC_PATH="$work${LEAN_SRC_PATH:+:$LEAN_SRC_PATH}"

# Preserve Lake's working directory in case its paths are relative.
# Reuse the repository's audit of both the source and Lean's JSON reports.
python3 -I -B - "$root" "$work" <<'PYTHON'
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, sys.argv[1])
from verify_lean import audit, scan

work = Path(sys.argv[2])
modules = ("CHBase", "CHPower", "CHFiniteTransfer", "Finite")
reports = 0
for mod in modules:
    src = work / f"{mod}.lean"
    expected = scan(src)
    if mod == "Finite" and not {"CH.bound96a", "CH.triangle_shifted",
            "CH.triangle_finite", "CH.triangle_65", "CH.triangle_48"}.issubset(expected.values()):
        raise SystemExit("Finite: missing axiom checks")
    print(f"Checking {mod}", flush=True)
    result = subprocess.run(
        ["lean", "--json", f"--root={work}", "-DwarningAsError=true",
         "-o", work / f"{mod}.olean", src],
        stdout=subprocess.PIPE, text=True,
    )
    if result.returncode:
        raise SystemExit(result.stdout or f"Lean failed for {mod}")
    audit(mod, result.stdout, expected)
    reports += len(expected)
    subprocess.run(["leanchecker", "-v", mod], check=True)

print(f"PASS: {len(modules)} local modules replayed, {reports} axiom checks")
PYTHON
CHECK
