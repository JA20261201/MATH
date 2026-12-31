# Exact minimum 2-integral product count at energy at most four

> **Update (28 December 2026):** the [matched energy-four endpoint](Matched-Third-Loss-Exact-Four.md) is now settled for every integer d=Q≥2, ordinary and border CP. Any statements below describing the matched optimum as open record this earlier research stage. Restricted-family and lower-bound statements remain unchanged.

## Exact scope
Let X=dT+R+dQB, with integer B and v₂(d)=v₂(Q)=1. At energy four, the six four-unit support orbits left by the previous necessary complex CP/border-rank conditions do not permit a sum of six decomposable tensors over Z_(2) (even over Z₂). This proves the restricted lower bound 5 for decompositions of **the scaled tensor X** with 2-integral summands/factors when combined with the earlier exclusions at energies ≤4, including the ±2 single-cell case. It does not exclude six complex terms, normalized denominators divisible by 2, or border rank. No publication or Lean proof claimed. At d=Q=2 the original minimum is still 4, 5 or 6 over C. At equal 2-adic valuation 1 throughout, X mod 4 = 2T+R. All-positive R suffices because local diagonal ±1 operators realize all 16 sign patterns on each of the six sites quadruples; they preserve 2T mod4. The verifier exhausts all 4096 local sign masks to confirm.

## Why the finite test covers arbitrary integral lifts
If X has six or fewer 2-integral product summands, scale a scalar coefficient from each tuple of factor vectors so every nonzero vector in each factor is 2-primitive. In any saturated balanced cut (six Smith factors of valuation <2), X has rational rank at least 6. Thus it has exactly six nonzero terms and cut rank 6. All six primitive pair vectors lie in the row and column spaces respectively, since the rank-6 cut factorization uses six columns in each factor. The primitive kernel lattice of X on each side has rank three, whose image mod 2 has dimension three: the lattice is saturated and splits over the DVR. Its reduction lies in the liftable kernel of X mod 4 (the binary vectors admitting a lift annihilated mod 4). In a saturated cut that latter kernel also has dimension three by Smith form, so they coincide. Hence each primitive direction in each product annihilates every lifted binary kernel vector on its pair side. Ignore deficient cuts, deliberately weakening the sieve. Independently compute the liftable kernel of a 9×9 M by trying every binary v; a lift exists iff Mv=0 mod 2 and Mv/2 mod 2 belongs to the binary image of M. This produces primitive binary product pools of just 43, 48, 86, 82, 111, 77, in the code's support order.

Odd coefficients may be absorbed into one factor; their first-order freedoms span the tangent space at the binary product direction m (replace a vector in one factor by any of three unit vectors). A coefficient 2 mod 4 produces 2m, and valuation ≥2 contributes zero mod 4. For any parity decomposition take its distinct odd-multiplicity directions L; enumerate these by XOR meet-in-the-middle. No subset with fewer than three directions occurs. With six slots available, there can be at most one extra pair of coincident odd directions (allow this pair at any pool point including a member of L). Such a pair contributes 2m and 2 times a tangent vector; m lies in its own tangent, so its complete possible high bit is just that tangent. The allowed number of spare even terms is at most 6−|L|−2d with d=0,1 indicating a duplicate pair. Carry from adding binary odd products must be included: starting lo=hi=0, hi XOR=lo&m; lo XOR=m. Subtract this carry from the sought high bit. Pass to the quotient by odd-term tangent span; check whether resulting target is a sum of at most the available even product directions, which can be repeated. All six fail; the positive control constructs genuine six-term tensor with nontrivial odd tangent and two even coefficients and succeeds. Only a restricted arithmetic-rank conclusion follows.


## Seven-term integer upper bound (d=Q=2)

For the support (1,5,43,76), with all positive errors, take seven product tensors with the following factors (digits are vector coordinates; slash separates factors):

```
322/122/112/210
320/102/012/211
232/212/201/210
201/201/212/210
200/101/011/011
002/010/100/011
222/111/101/010
```

The script verifies all 81 congruences against 2T+R modulo 4. Their sum X is integral, so B=(X−2T−R)/4 is an integer tensor and E=4. Thus for matched precision d=Q=2 the minimum number of 2-integral product summands over all admissible X with E≤4 is **exactly seven**. The lower bound combines the earlier unrestricted complex exclusions for E≤3, the single-site ±2 case, the 42→18→6 gate, and this six-orbit exact enumeration. Equally, any rational six-term decomposition on this grid would have to involve nonintegral terms at 2 whose negative valuations cancel. This is not a claim that the minimum over complex factors is seven.

## Why the integrality restriction cannot simply be removed

For a concrete counterexample in the same ambient format, take u=e₀+t e₁, t=2^k, k≥1, and

    Y=(u^⊗4−e₀^⊗4)/t + e₀₂₁₁+e₁₂₂₂+e₂₀₁₂+e₂₁₂₀.

This integer tensor has six rational product terms. Modulo 2 the first quotient becomes the sum of the four words containing exactly one 1 and three 0s. In each pair of modes the four extra projected labels are distinct, avoid 00, and never contain both 01 and 10. The replay checks this condition. Consequently every balanced flattening has six independent vectors on each side and exactly six unit Smith pivots: its ordinary rank is six. Yet in the AB cut the reduced column space has basis E₀₀, E₀₁+E₁₀, E₀₂, E₁₂, E₂₀, E₂₁. Every rank-one matrix in this space has M₁₁=0 and M₀₁=M₁₀, so the top-left determinant forces M₀₁=0 over any residue field extension. Rank-one matrices span at most five dimensions, not six. An integral-at-2 decomposition into at most six terms would reduce to such a decomposition, impossible. Even fully saturated cuts in format 3⁴ therefore do not force 2-integral factors or scalar coefficients. Y is not of the OLS3 grid form; the complex/border rank endpoint remains open. The remaining difficulty is to control denominators, collisions and residue extensions using features specific to OLS3.

## Reproduction

Run `node supplements/oa-cut-rigidity/new-evidence/check_integral_six_product.js`. The exact script independently tests all six orbits, exhausts parity subsets with duplicate terms and even terms, includes a first-order positive control, and verifies the seven-term construction. Run the preceding [shared unrestricted obstruction checker](new-evidence/check_tensor_lift_obstruction.js) for coverage. Written proof and exact computation, not Lean formalization or peer review.

**中文摘要。** 匹配精度 d=Q=2 时，在能量不超过 4 的所有允许整数修正中，缩放张量的 2-整系数乘积项数最少恰好为 7。六项不可能，七项有明确整数构造。一般复数分解仍未排除：本文给出同尺寸六项有理分解、三个切面均饱和，却无六项 2-整分解的反例。新结论精确重放通过，尚未 Lean 形式化。
