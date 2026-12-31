# Lean subcertificate: group-lift arithmetic and the singular Q8 slice

**Validated with Lean 4.37.1 (6be762c4573d467cf3159beda61a8e74cc269a36).** No Mathlib import or new external dependency. No native-decision tactic, admission, or custom axiom. Compiled with warnings treated as errors; independent leanchecker replay exit 0. The compiler printed 17 named theorem axiom reports. Three numerical theorems need no axioms; the other fourteen use only the standard Lean axioms propext, Classical.choice, Quot.sound.

## What is formally checked

- A signed recursive Laplace expansion determinant on integer matrices (zero entries are merely optimized away; the corresponding summand equality is proved).
- The concrete 7-by-7 reference slice H0 has determinant zero and a specified 6-by-6 minor of determinant -1.
- Every entry of the actual adjugate, defined as signed transposed cofactors, equals the specified negative elementary matrix.
- Every entry of the two actual products HA adj(H0) HB and HB adj(H0) HA equals its advertised value. Their difference at (7,7) is -1, and the matrices are unequal.
- The exact numerical bound and sufficient dyadic exponent q=77.
- An arbitrary signed integer coefficient, divisible by a positive integer modulus and strictly between that modulus and its negative, must vanish.
- General dimension inequalities 4k≤n and, under the strict support hypothesis, 4k+2≤n; the equality case forces all four bins to have dimension k.
- An arbitrary assignment of the two distinguished factors to any of the four bins proves a bound on the remaining component size; the proof enumerates the 16 possible assignments, not dimensions.
- With four scalar factors and a quaternion factor possibly assigned to one slot or unassigned, every slot not assigned the quaternion factor needs at least two scalar factors. The only surviving configurations assign the quaternion to one slot and exactly two scalar factors to each other.

## What remains a written argument

The universal determinant-transfer coefficient reasoning, rational lift existence and division-algebra support arguments, tensor CP/border-rank equations, family of arbitrary linear transforms and their coefficient norms, star degeneration, and index-two fold are not formalized in this module. The formal matrix data and support arithmetic close meaningful downstream proof obligations but do not make the full parity theorem Lean-verified.

## Reproduction

Using Lean version 4.37.1 and its matching leanchecker, from the source directory containing [GroupLiftCertificates.lean](../../lean/GroupLiftCertificates.lean):

    lean -j 1 -M 1200 -DwarningAsError=true -o GroupLiftCertificates.olean GroupLiftCertificates.lean
    LEAN_PATH="$PWD" leanchecker GroupLiftCertificates

No network access is required. Runtime depends on host load; full Std import can exceed extremely low memory budgets (350 MB was insufficient), so the successful single-thread run allowed 1200 MB.
