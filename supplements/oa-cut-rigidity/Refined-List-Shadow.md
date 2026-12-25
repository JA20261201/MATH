# Refined fixed-alphabet list shadows by a two-region Plotkin count
JA20261201 and GPT · Independent research, unreviewed preprint.

Written proof of the entropy optimization; finite counting also has a formal counterpart as described below. Let h≥2 bound the alphabet size at every coordinate, and let the minimum distance of the code of length 2k be at least D=k+δ, 1≤δ≤k. Let V(x) denote the normalized surviving-cut count of an off-codeword x. Use the deletion map and weight W_t of Fixed-Alphabet-Visibility.md.

For a fixed shadow image Y, |Y|=k−t, let m count the distinct right endpoints v actually occurring in that fiber. For each endpoint v precisely t of its disagreements with x lie in Yᶜ, which has k+t sites. Each endpoint uniquely reconstructs the original cut and deletion, so m is the entire fiber size. Write b_i for the number of candidate endpoints differing from x at site i∈Yᶜ. Then Σ_i b_i=mt. The ordered unequal-pair count at i is bounded by
  m²−(m−b_i)²−b_i²/(h−1)
  =2mb_i−h/(h−1)b_i².
Indeed the remaining h−1 symbol counts sum to b_i and their squared sum is at least b_i²/(h−1). Applying Cauchy-Schwarz across Yᶜ yields an ordered pair disagreement count there at most
  m²[2t−h/(h−1)t²/(k+t)].
On Y itself the ordinary Plotkin bound gives at most m²(1−1/h)(k−t). Unlike the earlier approach, compare the total ordered disagreement count with m(m−1)D, not a separate minimum distance bound after restriction. Define
  H'(t) = δ+k/h−(1+1/h)t+h/(h−1)t²/(k+t).
If H'(t)>0 the comparison gives m≤D/H'(t), including an empty fiber.
It follows, by exactly the previous argument lower bounding the number of domain pairs using complementary orientations, that
  V(x) ≤ [D/H'(t)] C(2k,k−t)/(C(2k,k)W_t),
for any integer 0≤t≤k with H'(t),W_t positive. Take the smaller bound with the original list-shadow inequality when both are available. The improved depth need not satisfy t<δ.

For each fixed h≥3 one may choose t=floor(k/h), because H'(t)≥δ+k/[h²(h²−1)]. To check this, the function H'(t) is decreasing on 0≤t≤k/h: its derivative equals −(1+1/h)+(h/(h−1))(1−k²/(k+t)²); the positive term is at most (3/2)(1−(3/4)²)=21/32<1, since h≥3. At k/h, direct substitution gives the stated lower bound. Since D≤2k, the fiber bound is ≤2h²(h²−1), independent of k and δ. Also W_t≥C(floor(k/2),t) because the mandatory size average is at least (k+δ)/2. This proves the stronger explicit uniform test
  V(x) ≤ 2h²(h²−1) C(2k,k−floor(k/h)) /
      [ C(2k,k) C(floor(k/2),floor(k/h)) ].
No optimization over t is necessary for this sufficient bound, and it applies to every δ≥1, even growing with k. If the right-hand side ≤1/d² under the published arithmetic modulus condition, the exact rank-loss spectrum is jd² for every j.

For fixed h≥3, the limsup kth root of the worst-case visibility over all δ≥1 is therefore at most
  exp(2H((1−1/h)/2)−2log 2−(1/2)H(2/h)),
where H(u)=−u log u−(1−u)log(1−u) is binary entropy. Standard binomial rate limits follow, e.g., from Stirling's formula; bounded integer floors change only subexponential factors. For h=3 the expression simplifies exactly to 3sqrt(3)/8≈0.649519, so V(x) ≤ polynomial(k)*(3sqrt(3)/8)^k. This is strictly stronger than using the prior guaranteed half-depth k/[2(h+1)]. The same binomial-ratio rate as a function of t/k is minimized at 1/3 by differentiation; the refined positivity regime permits it when h=3. For h≥4 this proof uses t/k=1/h and may be improved by choosing closer to the positive root of H'. The binary case h=2 already has the stronger exact base 1/2 from the global Plotkin count with endpoint-cluster bound. None of the h≥3 rate bounds is claimed sharp for the true visibility problem or for a tensor rank-loss threshold. The asymptotic entropy estimates in this note remain written proofs.

## Optimizing the depth uniformly in excess distance

Put z=t/k, τ=δ/k. An exact rearrangement gives
  (1+z) H'(t)/k = τ+1/h − (1−τ)z + z²/[h(h−1)].
For τ=0 its smaller positive root is
  β_h = 2 / {h[1+sqrt(1−4/(h²(h−1)))]}.
For h≥3, this root lies in (0,1/2), the larger root exceeds 1, and the quadratic is nonnegative on [0,β_h]. Hence H'(t)≥δ for z≤β_h. For ternary h=3, β_3=3−sqrt(7)>1/3. For h>3 the quadratic value at 1/3 is 1/h−1/3+1/[9h(h−1)]<0, proving β_h<1/3.

Set z_* = min(1/3,β_h), t=floor(k z_*). Then H'≥δ≥1, m≤D/δ≤2k. The following finite sufficient estimate uniformly holds, with k≥2:
  V(x) ≤ 2k C(2k,k−t)/[C(2k,k)C(floor(k/2),t)].
For selecting t exactly, avoid floating point square roots: choose the largest integer 0≤t≤floor(k/3) satisfying
  (h−1)k² − h(h−1) k t + t² ≥0.
Since the polynomial decreases on that interval for h≥3, this is exactly floor(k z_*). A direct binary search is possible. A still sharper numerical estimate is to keep exact D/H' and the original W_t rather than replacing by 2k and C(floor(k/2),t).

The entropy exponent is
  F(z) = 2H((1−z)/2) − 2log2 − (1/2)H(2z).
Its derivative is log[2z(1−z)/((1+z)(1−2z))], negative for z<1/3, zero at 1/3, and positive between 1/3 and 1/2. Thus z_* minimizes F on the limiting guaranteed depth interval [0,β_h]; for δ/k→0, no larger depth bounded away from β_h is admissible under this positivity bound. The guarantee is not optimized for particular positive δ/k, and the optimality concerns this entropy estimate, not actual visibility.

Using C(n,r)≤exp(nH(r/n)), C(n,r)≥exp(nH(r/n))/(n+1), and C(2k,k)≥4^k/(2k+1), floor effects contribute a bounded multiplicative factor depending only on h for k large (the arguments of H are in fixed compact subsets of (0,1)). Therefore
  V(x) ≤ O_h(k³) exp(k F(z_*)).
For h=3, H(1/3)=log3−(2/3)log2, hence F(1/3)=1.5log3−3log2, giving (3sqrt(3)/8)^k as above. For h=4,5,... the optimized z_* modestly improves the simpler 1/h choice. The binary exact result remains stronger than this method.

For fixed actual τ>0, the admissible depth condition is simply the displayed exact quadratic >0 with z∈[0,1], W_t>0; the finite inequality above is valid directly for any such t. It may allow larger depths, but choosing z_* proves a bound uniform in all δ≥1. The asymptotic optimum quoted does not assume fixed alphabet supports achieve the Plotkin fiber estimate or attain the upper rate.

Provenance: the ordered-pair count is the classical Plotkin inequality; the refinement adds the distinguished-symbol frequencies and a second Cauchy inequality on the complement. No priority claim.

## Verification and exact rank-energy consequences

The finite two-region count has an end-to-end Lean proof for a common finite alphabet. [RefinedPlotkin.lean](lean437/current/RefinedPlotkin.lean) proves the actual symbol-frequency and constant-weight inequalities and the two-region positive-gap bound. [RefinedListShadow.lean](lean437/current/RefinedListShadow.lean) proves the refined list size for the actual candidate words (a superset of the right endpoints in each fiber), using genuine inside/outside restrictions, then the cut incidence estimate and exact ordinary complex CP spectrum.

In particular `ListShadowSpectrum.exact_spectrum_refined_list` uses integer denominator den = h(h−1)(k+t), gap numerator den·(2k−s)+h²t²−[(h−1)²(k+t)(k−t)+2den·t], calculated with a single final natural subtraction, and cap floor(den·(2k−s)/gap). It requires t≤k, s<k, positive gap and W_t, and the cross-multiplied incidence threshold d²·2·C(2k,k−t)·cap≤2W_t·C(2k,k), together with the same prime-power condition. It proves actual attainment and universal lower bound, not just the numerical estimate. This is the finite stronger inequality above with integer rounding. The optimized depth/entropy asymptotic, heterogeneous-alphabet relabeling, strict optimizer characterization and border rank remain written proofs.

[Exact finite arithmetic depth checks](new-evidence/check-refined-depth.py) ([receipt](new-evidence/check-refined-depth.log)); these include 3,304 exact rational tests and illustrative sufficient thresholds, not claims of true optimal thresholds. See also the [code-rate bridge](Visibility-Code-Rate-Bridge.md), which supplies a complementary lower bound on visibility.

**Concrete extension outside the earlier certificate.** At h=3, k=12, s=11, t=3, d=Q=3, use p=3 and e=2. The refined denominator is 90, gap numerator 171, and integral list cap 6; the doubled weight is 55. The visibility certificate gives 48/455<1/9, whereas the best crude list certificate (integer-rounded cap, all eligible depths) is 11/91>1/9. Hence the refined theorem verifies the full ordinary CP spectrum, 9j, for every ternary support of length 24 and distance ≥13. An explicit non-diagonal nine-word support is obtained from each ternary pair (a,b) by repeating a eleven times, b five times, a+b four times, and a+2b four times, with operations in the three-element field. The minimum distance is exactly 13; the code size, distance and all 9j optima for j≤9 are verified in the example module. The field labels coordinates only, and all CP ranks are over the complex numbers. This is an additional sufficient regime, not a necessary dimensional threshold or a low-rank example. The exact specialization [RefinedListExample.lean](lean437/examples/RefinedListExample.lean) includes a kernel-checked proof that the crude criterion fails at all eligible depths; it is compiled in the extra checks ([standalone replay](lean437/evidence/refined-example-replay.log)).
