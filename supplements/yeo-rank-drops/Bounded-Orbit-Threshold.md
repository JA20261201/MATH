# Ideal quarter-grid saturation for bounded nonunit-orbit degree

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This is a rigorous arithmetic subclass improvement using the independently audited cyclotomic q34 pointwise inequality, not merely a smaller fitted constant. It does not prove unrestricted q32 or q36. The later [norm-aware truncated torsion theorem](Norm-Aware-Truncated-Torsion.md) gives the same ideal matrix subclass threshold without a degree cutoff; the per-factor valuation estimate here is a distinct arithmetic result.

Let A integral, d=4, C=4I+A, N=2^{q+2}, h Smith factors of C divisible by N (zeros included), E=||A||². Let a be algebraic multiplicity of −4, J the rank of A on its generalized zero-primary L0=ker A^n, and X the squared spectral energy of retained even-constant irreducible factors after removing 0 and −4 primary spectra. From the exact saturated primary quotient and group estimate proved in [nilpotent-primary subclasses](Nilpotent-Primary-Subclasses.md),
q(h−a) ≤ 2J+ν₂ f(−4),
when a<h, with f the product of all monic irreducible even-constant factors of the residual characteristic polynomial, counted with multiplicities. If a≥h then Schur energy E≥16a already suffices.

Assume all these retained irreducible factors have degree ≤38. We prove the stronger per-factor arithmetic bound ν₂ g(−4)≤2 X_g, with X_g the sum of squared moduli of roots of one such factor g. (The letter g here denotes the integer polynomial, not the earlier Gram auxiliary function.) It is monic irreducible, g(0) nonzero even, roots avoid 0,−4,1 and primitive sixth roots. Its degree m≥1, X_g≥m by AM-GM from |g(0)|²≥1.

## 1. High valuation forces quantitative resultant gain at zero

If ν₂ g(−4)≤1 then ν₂ g(−4)≤2 X_g is immediate from X_g≥1.

Otherwise 4 divides g(−4), so 4 divides g(0) by integer coefficient congruence, and |g(0)|²≥16. The q34 audited scalar auxiliary inequality, summed over roots of g, gives
ln|g(−4)| +(33/25)ln|g(0)|² +(33/500)ln|g(1)|² +(113/2000)ln|Res(g,Φ6)|² ≤(184/125)X_g.
The last two logarithms nonnegative: their arguments are squares of nonzero integers (even-constant irreducible g cannot equal the odd-constant monic irreducibles x−1 or Φ6=x²−x+1). Therefore
ln|g(−4)| ≤ (184/125)X_g − (33/25) ln16.
If X_g≤85/2=42.5, this is ≤ln4·X_g. Exact constants: ln2>69314/100000 by the first five positive terms of 2 atanh(1/3). Thus
(85/2)(184/125−2·69314/100000)=3.6431
< (33/25)·4·69314/100000=3.6597792.
Since 184/125−ln4>0 (use ln2<.694), the worst X_g≤42.5 occurs at upper endpoint. It follows that ν₂ g(−4)≤ln|g(−4)|/ln2≤2 X_g.

## 2. Large average root energy needs no auxiliary gain

Let x=X_g/m≥1. From the original determinant estimate (sum |λ−1|²≥m by AM-GM from |g(1)|²≥1),
|g(−4)| ≤ (16+5x)^(m/2).
The function ln(16+5x)/x is strictly decreasing on x>0: derivative numerator 5x/(16+5x)−ln(16+5x)<1−ln16<0.
At x=10/9, the exact integer inequality
194^9 < 9^9 · 2^40
implies ln(16+5x)=ln(194/9)<4x ln2. Thus for every x≥10/9, ln|g(−4)|≤(m/2)·4x ln2=ln4·X_g, and again ν₂ g(−4)≤2X_g.

When m≤38, either x≥10/9 or X_g<(10/9)m≤380/9<42.5. The preceding cases prove ν₂ g(−4)≤2X_g for all retained factors. Summing with multiplicity gives ν₂ f(−4)≤2X.

## 3. Ideal-threshold subclasses and composition

If zero is semisimple, J=0 and Schur gives E≥16a+X. More generally if AᵀA preserves L0, the rational Gram-invariant subspace proof in [nilpotent-primary subclasses](Nilpotent-Primary-Subclasses.md) gives E≥16a+J+X even if zero defective. Then
q(h−a)≤2J+2X≤2(E−16a).
For q≥32 this yields E≥16h. The case a≥h was already trivial. Thus F_k=16k for every n≥k **within this class** (diagonal deletion attains equality).

Composable local version: Suppose each singular diagonal SCC C_i has −4 semisimple in A_i, and zero is semisimple or its generalized zero primary Gram-invariant, with all retained even-constant irreducible factors degree≤38 **locally**. The proof in [SCC composition](SCC-Primary-Composition.md) applies verbatim with c=2=b and M=b+32=34, because the exact per-factor valuation bound just proved replaces the prior spectral coefficient. Then L∞ finite torsion on each singular SCC≤2(E_i−16s_i), and truncated L≤32s_i+2(E_i−16s_i)=2E_i. Nonsingular blocks arbitrary have L≤2E_i by tree determinant argument; cross-couplings cost≤2||cross||². Hence L_{2,34}(C)≤2E. Each of h Smith factors divisible by 2^(q+2) for q≥32 contributes 32, including zeros, yielding E≥16h. Arbitrary cross-block coupling and global Jordan defects allowed. The local conditions, not global normality, are what this version uses.

## 4. Stronger bound: degree 72

The same argument improves the degree bound to 72 using the independently audited [richer q33 auxiliary inequality](Rich-Cyclotomic-Spectral-Charge.md), β=1.428 and coefficient α=1.211 on ln|g(0)|²; the additional cyclotomic resultant logs are nonnegative upon summing over irreducible even-constant factors. With ln2>.69314:
80(1.428−2*.69314)=3.3376 <1.211*4*.69314=3.35757016.
Thus X_g≤80 works, while degree≤72 guarantees X_g<80 when x<10/9. The degree72 theorem now follows, with the same global and local matrix hypotheses as §3. More generally, for a retained factor with high valuation let v₀=ν₂g(0)≥2. It suffices that m≤36v₀: if x<10/9 then X_g<40v₀, and the gain is at least 2·1.211·v₀ ln2. Exact rational comparison 40(1.428−2·.69314)=1.6688<2·1.211·.69314=1.67878508. This includes degree72. The higher-average-energy case is already covered by §2.

No claim of unrestricted q32, and no Lean claim. Exact comparisons are rational plus the displayed integer power inequality.

[Exact arithmetic certificate](evidence/bounded-orbit-constants.py) verifies the comparisons. Written proof, independently audited; no unrestricted conjecture claim.
