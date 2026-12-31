#!/usr/bin/env bash
# Replay the pinned third-party source and the local bridge with ONE toolchain.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
mathlib='' upstream='' fetch=0
while (($#)); do
  case $1 in
    --mathlib) mathlib=${2:?expected Mathlib checkout}; shift 2;;
    --upstream) upstream=${2:?expected CH96a checkout}; shift 2;;
    --fetch-cache) fetch=1; shift;;
    *) echo "Usage: $0 [--mathlib PATH] [--upstream PATH] [--fetch-cache]" >&2; exit 2;;
  esac
done
pin=58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
chpin=8e45dce68bef02c196f1c9ee8a7b311cd7a301df
tmp=$(mktemp -d "${TMPDIR:-/tmp}/ch96a.XXXXXXXX"); trap 'rm -rf -- "$tmp"' EXIT
if [[ -z $mathlib ]]; then
  git clone --quiet --depth 1 --branch v4.37.1 https://github.com/leanprover-community/mathlib4.git "$tmp/mathlib"
  mathlib="$tmp/mathlib"; fetch=1
fi
if [[ -z $upstream ]]; then
  upstream="$tmp/upstream"
  git init -q "$upstream"
  git -C "$upstream" fetch --quiet --depth 1 --no-tags https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar.git "$chpin"
  git -C "$upstream" checkout -q --detach FETCH_HEAD
fi
[[ $(git -C "$upstream" rev-parse HEAD) == "$chpin" ]] || { echo 'Unexpected CH96a revision' >&2; exit 1; }
mathlib=$(cd -- "$mathlib" && pwd -P)
[[ $(git -C "$mathlib" rev-parse HEAD) == "$pin" ]] || { echo 'Unexpected Mathlib revision' >&2; exit 1; }
cmp "$root/lean-toolchain" "$mathlib/lean-toolchain"
[[ $(<"$root/lean-toolchain") == leanprover/lean4:v4.37.1 ]] || { echo 'Unexpected repository Lean toolchain' >&2; exit 1; }
mkdir "$tmp/port"; git -C "$upstream" archive "$chpin" | tar -x -C "$tmp/port"
# Use only original proof source, never its old toolchain, dependencies, or build products.
cp "$root"/lean/{CHBase,CHPower,CHFiniteTransfer}.lean "$root/supplements/ch96a/Finite.lean" "$tmp/port/"
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
cd "$mathlib"
[[ $(lean --version) == 'Lean (version 4.37.1,'* ]] || { echo 'Expected Lean 4.37.1' >&2; exit 1; }
if ((fetch)); then
  mapfile -t imports < <(python3 -I "$root/supplements/ch96a/replay.py" "$tmp/port" --imports)
  (("${#imports[@]}" > 0)) || { echo 'Could not enumerate Mathlib imports' >&2; exit 1; }
  lake exe cache get "${imports[@]}"
fi
lake env python3 -I "$root/supplements/ch96a/replay.py" "$tmp/port" --build "$tmp/olean"
