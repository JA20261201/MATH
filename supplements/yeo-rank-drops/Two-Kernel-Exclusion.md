# Excluding two true kernel directions throughout the first three-drop gap

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed; no priority claim.

For the d=4,k=3 problem in [Yeo §9](https://hexagonmath.org/pdf/2612.05691v1), [our previous note](Terminal-Chain-Obstruction.md) established the sharp path lower through q=28 and the exact plateau from q=33. This note rules out the real-nullity-two branch at q=29,30,31,32. In particular q=30 is now also settled at the path lower, with equality when n≥48, by combining with the prior nullity-one exclusion. The only remaining full-lower-bound cases in this codimension are q=29,31,32, and in each of these any counterexample must have real nullity exactly one. This does not determine the cost when paths cannot fit, nor the general unrestricted question. The proof is a reviewed written proof, with exact scalar checks; not an end-to-end Lean certificate.

## 1. Review of the constraints

Assume a counterexample with real nullity s=2. Let e=||A||², C=4I+A, r=rank A−2, R=e−32, W=e−rank A. As in [Three-Drop-Refinement](Three-Drop-Refinement.md), we have W≥28 and the algebraic multiplicity of −4 is two. On the quotient by its saturated eigenspace let X denote the induced matrix (real-orthogonally expressed on the complement of ker C). Let m be the dimension of its nonzero generalized eigenspaces, D the nonzero spectral block, J=r−m the rank of its nilpotent part, and v=v₂(|f(−4)|), f being the monic integral characteristic polynomial of D. A nonzero Smith factor divisible by 4·2^q implies
```math
 q\le2J+v\le2r+2 .
```
The second inequality is the characteristic budget from Section 3 of the earlier refinement using R≤15. When W=28, the high-factor Gram exclusion of Section 4 there applies: there is only one singular SCC with W_B=28 and all other diagonal SCC rank costs are zero. Since r_B≤17, it excludes any nonzero characteristic factor with constant term divisible by 4, so v≤m. The same bound v≤m holds in general if no such factor occurs.

At q=29,30, e≤44 and hence r≤14. The budget forces r=14, e=44, W=28. Thus q≤2J+m≤2r=28, contradiction.

## 2. Terminal-chain variant with a high factor

Now q=31 or 32. Then e≤47, R≤15, and 15≤r≤17. The cases r=15 or 16 with every nonzero factor of constant term not divisible by 4 are immediate: v≤m gives q≤2r−m, which is impossible for r=15. For r=16 put δ=2J+v−q; the budget forces 0≤δ≤1 and R<r, so the terminal lemma in the previous note applies (J=0 would require R≥m=r).

Suppose r=15 or 16 and there is a factor with constant term divisible by 4. Then |det D|≥4, because the other factors have nonzero integral constant terms. Thus
```math
 \|D\|_F^2\ge m16^{1/m},
```
by determinant AM–GM. In particular m≥1, m≤11 (the exact rational checks below exclude m≥12 with energy ≤15); J=r−m≥4.

Let ℓ be the maximum zero-Jordan-block length and t₀=ℓ−1. The polynomial annihilator bound from the preceding note gives ℓ≥J+1−δ/2. If r=15 then δ≤1 and t₀=J. If r=16 then δ≤3 and t₀ is J or J−1. In both cases the longest chain is unique: when t₀=J it carries all nilpotent rank; otherwise it carries all but one unit of that rank and has length at least 5. Thus the rank-one map T=C A^{t₀} f(A) is nonzero. The orthogonal kernel-layer calculation in [Terminal-Chain-Obstruction](Terminal-Chain-Obstruction.md) applies without change with t₀ rather than J; it uses only uniqueness of the longest chain and X^{t₀+1} f(X)=0.

In that calculation, write a=||U₀||², S=||D||²+||U₁||², and B=||N₀||², using the same orthogonal blocks. We have a+S+B=R≤15, S≥m16^(1/m), and
```math
 \|T\|_F^2\le (16+a)(B/t_0)^{t_0}(S/m)^m .
```
For fixed S, replacing B by 15−a−S, the expression decreases in a because 15−S≤16 t₀. Maximize at a=0. The product in S then decreases for S≥m16^(1/m), since the unconstrained maximum has S/m=15/(m+t₀)≤1. Hence, with the positivity of the remaining budget necessary,
```math
 \|T\|_F^2\le256((15-m16^{1/m})/t_0)^{t_0}.
```
The exact rational script evaluates this for every feasible m. If m+t₀=16 the bound is <1, impossible for a nonzero integral matrix. If m+t₀=15 the bound is <4, while the effective deficit 2t₀+v−q is at most 1, so torsion transfer forces the single Smith factor of T to be divisible by 2. This also is impossible. Thus both r=15 and r=16 branches are excluded.

## 3. The r=17 branch and coordinate peeling

If r=17, necessarily E=47, R=15, W=28. As recalled, v≤m. Then δ=2J+v−q≤34−m−q≤3−m. If δ≤1, the terminal lemma applies directly. Otherwise m=0 or 1 and 2≤δ≤3. The argument below deletes terminal coordinates and preserves the two-unit gap R≤r−2, preserves m and v, reduces r,J by one, and reduces q by two, thus preserving δ. Throughout the same polynomial modulus argument applies. We consider only states where J≥1; the terminal state J=0 would have R≤m−2, impossible by the eigenvalue energy bound.

The nilpotent longest block length is forced to be J or J+1. If there is a tie for longest, J can only be 2 (two blocks each of length 2). For m=0 this would mean R≤0, contradicting a nonzero nilpotent part. For m=1, the only case with δ≥2 initially and m=1 has v=1 (q=31 initially), so its integer eigenvalue is even, λ=±2 because |λ|²≤15; R≥4 then contradicts R≤r−2=1 at J=2. If its valuation were zero then δ≤1 initially, already excluded. Thus whenever a longest block is relevant and J is positive it is unique, except cases already ruled out. The modulus parameter stays nonnegative where needed: for J≥2, q=2J+v−δ≥1, while J≤1 here contradicts the residual energy bound (m=0 gives R<0, m=1,v=1 gives R≤0<4).

Let t₀=ℓ−1. With t₀=J, the terminal map is integral rank one and
```math
 \|T\|_F^2\le16(R/r)^r\le16(1-2/r)^r<2
```
for r≤17, by the exact integer inequality at r=17 and monotonicity in r (or direct finite checks). Thus T has exactly one entry ±1. As in the preceding note its image is in ker A and in im A, so deleting the corresponding coordinate removes a zero column and a nonzero row. The characteristic nonzero block and v are unchanged; real nullity remains two; rank falls exactly one and e falls by at least one. The quotient cokernel kernel is killed by 4, so the projected cyclic torsion class has order at least N/4; use q−2. This verifies every invariant stated above.

If t₀=J−1, then when m=0 the effective rank m+t₀=r−1 and R≤(r−1)−1. The terminal map has norm²<8 by the terminal scalar estimate (or direct Bernoulli) with effective rank at most 16, and its entries are even by effective deficit δ−2≤1. Thus it has one entry ±2, and the deletion argument again applies.

If t₀=J−1 and m=1, the remaining even eigenvalue costs energy at least 4. Apply the sharper product bound in Section 2 with m=1 and S≥4; optimizing forces S=4 and a=0, giving
```math
 \|T\|_F^2\le64((r-6)/(r-2))^{r-2}<4
```
whenever the numerator is positive (since (1−4/n)^n≤exp(−4) for n>4 and 64 exp(−4)<4). Otherwise the required energy is impossible. But effective deficit δ−2≤1 means T is nonzero and all entries are even. This branch is excluded.

The peeling therefore either immediately contradicts the bound or reaches a state already impossible by residual energy. This excludes r=17 and finishes the nullity-two branch at q=31,32. It does not exclude real nullity one at q=29,31,32.

## Reproduction

[Exact rational root and norm checks](evidence/two_kernel_checks.py) reproduce every finite scalar comparison without floating point. The underlying polynomial transfer and rank-one norm/deletion are reviewed written arguments; previous conditional scalar Lean modules remain separately identified in [the verification guide](VERIFICATION.md).
