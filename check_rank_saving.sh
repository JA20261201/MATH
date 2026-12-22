#!/usr/bin/env bash
# From the Mathlib v4.37.1 checkout: lake env bash /path/to/MATH/check_rank_saving.sh
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lean --version
modules=(RankSavingLaw RankSavingBounds RankSavingBlocks RankSavingScale RankSavingXor)
# Only copy sources. A cached local proof object must never satisfy one of these imports.
for mod in "${modules[@]}"; do
    cp "$src/$mod.lean" "$work/"
done
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
for mod in "${modules[@]}"; do
    printf '\nChecking %s\n' "$mod"
    lean --root="$work" -DwarningAsError=true -o "$work/$mod.olean" "$work/$mod.lean" | tee "$work/$mod.log"
    expected=$(grep -c '^#print axioms ' "$work/$mod.lean")
    actual=$(grep -c 'depends on axioms:\|does not depend on any axioms' "$work/$mod.log")
    test "$expected" -eq "$actual"
    if grep 'depends on axioms:' "$work/$mod.log" | grep -Ev 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$'; then
        printf 'Unexpected axiom report in %s\n' "$mod" >&2
        exit 1
    fi
    leanchecker -v "$mod"
done
printf '\nAll five modules passed compilation, axiom checks and replay.\n'
