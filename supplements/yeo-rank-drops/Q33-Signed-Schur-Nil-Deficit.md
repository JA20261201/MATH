# Direct nilpotent rank-deficit bound from the signed Schur unit resultant

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.
Dec25 q33 new independent analytic resource; no full-domain closure claim.

Use d=4, A integral, split K=ker(4I+A) and K⊥ with A=[−4I,U;0,X]. R=||U||²+||X||²>0, A0=||X||²/R, η0=||U|ker X||²/R, η_E=||U|E1||²/R, E1=(ker X)⊥ in K⊥. Let r1=rank X, b1=r1/R, λ0=ln vol(X)/R. For full integral Gram AᵀA let u be multiplicity of exact root16, t_m=(s−u)/R (can be negative, use actual value or valid upper). Let κ_E=rank(U|E1)/R. Write D=16I+U0U0ᵀ with U0=U|ker X, UE=U|E1; X_E=X|E1; B=X_EᵀX_E>0.

## 1. Exact scalar inequality
For all x>0, including x=1, and ε=1/8,
 x−1−1.3 ln x−.65 ln max(|x−1|,ε) >= 1.5(1−x)_+.            (A)
All decimals here are exact terminating rationals. For 0<x≤7/8 the LHS minus RHS equals f(x)=2.5(x−1)−1.3ln x−.65ln(1−x), strictly convex. At x=.368, using ln(.368)<−.999 and ln(.632)<−.458 gives f(.368)>.0164, and direct rational derivative −.005<f'(.368)<0. Thus its tangent on this interval is >.0164−.005(.875−.368)>0. For x≥9/8 the difference is g(x)=x−1−1.3ln x−.65ln(x−1), strictly convex. At x=2.42 using ln2.42<.884, ln1.42<.351 gives g(2.42)>.04265, and 0<g'(2.42)<.006. Its tangent for x≥1.125 is >.04265−.006(2.42−1.125)>0. On [7/8,1], use ln x≤0 to lower bound difference by −2.5/8+.65ln8>0. On [1,9/8], use ln x≤x−1≤1/8 so difference≥−1.3/8+.65ln8>0. All claimed elementary log bounds follow, e.g., by substituting respective exact rational arguments y in t=(y−1)/(y+1) into 20 terms of ln y=2Σ_(k≥0)t^(2k+1)/(2k+1), with absolute remainder <=2|t|^41/[41(1−t²)]. At x=1 the smoothed term gives positive .65ln8, so do NOT set it to zero in this argument.

## 2. Remove the multiplicity mismatch charge using signed eigenvalues
The unit Schur matrix from [full-Gram Schur resultants](Active-Half-Root-Schur-Resultant.md) §§5–8 is S=I−B+Q, Q=UEᵀ(D−I)⁻¹UE>=0. Put B'=B−Q, which need not be positive. Let x_i,x_i' be the decreasingly ordered eigenvalues of B,B'. By min-max x_i>=x_i' individually and Σ_i(x_i−x_i')=tr Q <=η_E R/15. Let J={i:x_i'!=1}; x_i' can be negative or zero and log|1−x_i'| is nevertheless defined on J. Eigenvalue1 of B' corresponds exactly to zero eigenvalue of S.
On i∈J apply (A) to x_i (positive, including exact1). Function y↦ln max(|1−y|,ε) on all real y is 1/ε-Lipschitz (piecewise derivative magnitude≤1/ε; continuous). Thus
 x_i−1−1.3ln x_i−1.5(1−x_i)_+ >= .65 ln|1−x_i'| −5.2(x_i−x_i').
For i∉J, x_i'=1 implies x_i>=1. Deficit is zero, and x_i−1−1.3ln x_i >= −.3(x_i−1)=−.3(x_i−x_i'). The two index groups are disjoint, so the total charge is at most 5.2 tr Q, not the sum of two trace charges. Summing yields
 A0−b1−2.6λ0−(1.5/R)Σ_i(1−x_i)_+ >= (.65/R)ln|pdet S| − (5.2/15)η_E.       (B)
Here pdet S is signed product of nonzero eigenvalues; take absolute, empty product1. No multiplicity-comparison penalty appears. This is strictly stronger than applying unsigned Mirsky to all singulars and subtracting the uncertain number of exact X-unit roots.

## 3. Integer resultant and nil deficit
Same exact Schur leading Taylor coefficient at1 as in Active-Half-Root-Schur-Resultant §6 gives
 ln|pdet S|/R >= −t_m ln15−η0/15−Jpers(κ_E,16η_E/225),
where Jpers(k,c)=k ln(1+c/k) for k>0 and 0 at k=c=0. The derivative factor S'(1)=I+UEᵀD(D−I)^−2UE has update positive, rank≤κ_E R, trace≤16η_E R/225. Restrict to kernel S, use AM-GM/log concavity on its nonzero update eigenvalues; this gives the sharpened perspective bound. If not tracking κ_E, substitute Jpers≤16η_E/225. Other terms follow from cancelling exact roots16,1,0 in the full integral characteristic and integer nonzero evaluation, already proven in cited note. No repeated charge.
Let Z be the rational generalized zero-primary of X with nilpotent N=X|Z, J0=rank N, v0=||N||²/R, j0=J0/R. Because ker X=ker N⊂Z, the subspace Z⊖ker N is contained in E1 and has dimension J0. Restricting B to this subspace gives trace ||N||² (ker N annihilated and N images lie in Z). By Ky Fan min-trace, trace≥sum of smallest J0 positive B eigenvalues >= J0−Σ_i(1−x_i)_+. Hence j0−v0 ≤Σ_i(1−x_i)_+/R, even if the left side is negative. The same argument applies to any isometric restriction with domain a dimension-jR subspace of E1, energy vR, or to X compressed with an extra orthogonal image projection ONLY if that projection has no energy loss (e.g., nilpotent restriction inside invariant subspace).
Combining with (B) proves the new row
 1.5(j0−v0)+2.6λ0 <= A0−b1
    + .65[t_m ln15+η0/15+Jpers(κ_E,16η_E/225)] +(5.2/15)η_E.       (C)
Valid scalar weaker affine replacement Jpers≤16η_E/225. No κ_E ln8 term. Can also take best of (C) and earlier absolute-resultant/logdet constraints. Example lead's approximate q33 survivor η=0,b1=.96,j0=.623924,v0=.53123,λ0=.005745,t_m=0 violates (C): LHS>.153, RHS=.04. Exact unit-rank proof applies arbitrary dimensions and any precision grid; the numerical witness is diagnostic only.

## 4. Extension to all-power first-volume restrictions
For generalized-zero chain W_t=im X^t, the nilpotent domain restriction N_t=N|im N^t has kernel containing ker X∩im N^t, and its nonzero domain (im N^t)⊖ker N_t is orthogonal to that intersection, not necessarily to full ker X. Project that domain onto E1: X unchanged, but projected volume and angles may weaken naive rank-trace. Thus do NOT assert the simple j_t−v_t ≤ global deficit row for t>0 without additional control of that angle. For t=0 the inclusion is exact and (C) requires no extra condition. For powers X^j, analogously apply to nil domain of X^j, using Schur at1 with A^j, d replaced by d^j and cross U_j; see all-power pdet note. This extension is optional and not used in (C).
## 5. The same signed matching removes the multiplicity cost in shared three-log upper
Retain J={i:x_i'!=1} from §2. For i∈J use the prior smoothed three-log scalar in Active-Half-Root-Schur-Resultant §8 with smoothing ε=1/8, now interpreted including x_i=1 (positive smoothed unit term there). For i∉J we have x_i>=1, and base x_i−1−.512 ln x_i−.085 ln|2x_i−1| is nonnegative: its value at1 is zero, derivative at1 is .318, and second derivative positive on [1,∞). Consequently on omitted indices no extra cost at all, and no deficit due to rank mismatch. Sum over all indices, keep half log universally smoothed, and use on J unit Lipschitz + pdet S as §2. Half-resultant lower comes directly from §7 with logdet sharpening or original trace bound. This gives exact improved shared row
 1.024 λ0 <= −(b1−1+η)
    + .036[t_m ln15+η0/15+Jpers(κ_E,16η_E/225)+8η_E/15]
    + .085[t_m ln31+2η0/31+Jpers(κ_E,16η_E/31)].          (D)
No .036 κ_E ln8. The original signed smoothing uses trace/ε on J only, so safe irrespective of rank S; half smoothing uses logdet refinement. This is strictly stronger than the old eq(10) when κ_E>0. Both (C),(D) are separate necessary rows, not additive resource charges. All endpoint exact-unit handling was stated explicitly.

## 6. Stronger rational constants from the Gram negative-part inequality

The independently verified [Gram negative-part scalar](Q33-Gram-Negative-Part.md) works with a=1.3, b=.72, c=1.55. Its smoothed version with epsilon=1/8 is still nonnegative after subtracting c(1−x)_+: outside the smoothing interval use the original proof; on [7/8,1] the remaining difference is at least −2.55/8+.72 ln8>0, and on [1,9/8] it is at least −.3/8+.72 ln8>0. It includes the exact value x=1. Repeat the signed matching argument of §2, with Lipschitz charge .72/epsilon=5.76 and omitted-unit charge .3, both on disjoint groups. This yields the independently audited row

```math
 1.55(j_0-v_0)+2.6\lambda_0\le A_0-b_1+
 .72[t_m\ln15+\eta_0/15+Jpers(\kappa_E,16\eta_E/225)]
 +(5.76/15)\eta_E .
```

As before a fully affine version substitutes Jpers<=16 eta_E/225. It is a bound on actual X nil energy and log-volume, not a full q33 closure or a new Lean theorem.

The improved constants in §6 also permit epsilon=1/2: on [.5,1], minimize the convex expression 2.55(x−1)−1.3 ln x+.72 ln2 at x=26/51, where it is positive (greater than .12 by the same exact rational log enclosure); on [1,1.5] the bound −.15+.72 ln2 is positive. Exterior intervals are already covered by the unsmoothed scalar proof. Use the disjoint charge max(.3,1.44)tr Q rather than 5.76tr Q to strengthen the final eta_E coefficient to 1.44/15. The same exact integer-resultant proof applies.
