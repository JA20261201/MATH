# Three rank drops at d=4: further exact precision intervals

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed; no claim of priority.

We refine the first unresolved codimension in [Yeo's §9 question](https://hexagonmath.org/pdf/2612.05691v1). Throughout d=4, b=2, k=3, N=4·2^q, t=ceil(q/2); the integer model, Gram rank cost, torsion transfer and selected-minor inequalities are in our [first](Rank-Drops-Beyond-Two.md), [second](High-Precision-Extensions.md) and [third](Precision-Interpolation.md) notes.

**Result:** F_3≥3t for every q≤28, with equality if t≤16 and the three paths fit. Also F_3=48 for every q≥35 and n≥3. In particular the intermediate gap in this codimension is now q=29,…,34; some individual nullity cases inside it are excluded below. These are sufficient proven ranges, not a minimal threshold claim. Some scalar and integer filtering steps are Lean verified; the complete matrix proof below is a written proof, not yet end-to-end Lean.

## 1. Nullity one

Let E be the energy of a violating error. It suffices to prove the claims at q=27,28,34, and for additional isolated precision values we treat q=30,33 as well. For q≥34 the target is 48, so monotonicity in q extends the nullity-one obstruction at q=34 to every larger q. Put L=min(t,16). Assume E≤3L−1 and s=1. The previous component argument using Yeo's first two losses and nonsingular theorem shows that the unique singular weak block must carry all three required Smith losses. A nonsingular component carrying any allocated loss costs at least L per loss by Yeo; a singular component allocated one or two costs at least L per loss by Yeo's first-two-drop results. In the remaining block let e≤3L−1, m its size, p=e−m+1, u=rank of A on that block, w=e−u, alpha=ln(5/4)/ln 4<1/6. The Gram rank bound gives w≥14, the singular SCC surplus gives p≥1+13/2>4, and u≤m gives p≤w+1.

Use the omitted-row tree lemma of Section 2 of [the preceding note](Precision-Interpolation.md). Its two necessary inequalities, with h≥3 and s=1, imply the strict integer bounds
```math
 6(q+2)+6p+4<6e+p,\qquad 6q+6w+4<6e+p .
```

Choose a singular strongly connected block B of A on the offending weak block. Let W be its energy minus rank, z its order minus rank. Then 14≤W≤w, W+1≤p+z. Again, all its rows and columns are nonzero; hence its product P of nonzero squared singular values is at least (z+1)² (the row/column exchange-basis argument in the third note). A top squared singular value x≥16 gives ln P≤ln x+W−(x−1)≤ln16+W−15. Therefore
```math
 (z+1)^2\le16\exp(W-15).
```
For the five q values, the second strict integer constraint, p≤w+1 and e≤3L−1 imply w≤17 (indeed 5w<6(e−q)−3). The preceding product estimate implies z≤1,3,5,9 for W=14,15,16,17 respectively. These are strict integer consequences of the elementary bounds 8/3<exp(1)<2.719; the exact series checks are given in the reproducibility script.

The **entire remaining finite integer filter**, not an enumeration of matrices, is verified in Lean by [HighPrecisionFiniteFilter.lean](high-precision-lean/HighPrecisionFiniteFilter.lean). Its conclusions for q=27,28,30,33,34 are as follows:

- q=28,34: no tuple satisfies the necessary inequalities.
- q=27,30,33: the only tuple is e=q+14, p=13, w=W=15, z=3. (The script also independently lists the integer tuples.)

We exclude the singleton tuple as follows. The selected SCC has surplus W−z+1=13, exhausting the entire weak block surplus. The lower estimate P≥(z+1)²=16 and the upper estimate P≤16 exp(W−15)=16 are equalities. Equality in ln x≤x−1 for each remaining nonzero squared singular value forces them all to be 1, and the top one to be 16. A real eigenvector of A_B for −4 is then a reducing singular direction: its image has norm 4, so it belongs to the top singular subspace and A_Bᵀ acts on it by −4. The orthogonal complement has operator norm at most 1. In particular −4 is simple, and every remaining nonzero eigenvalue is an algebraic integer whose conjugates all have modulus at most 1. Its minimal polynomial has nonzero integral constant term of modulus at most 1, so each such polynomial has constant term ±1.

All other SCCs have zero internal surplus, since the selected SCC exhausts p; a non-singleton strongly connected digraph has at least one internal nonzero in each row and therefore positive surplus. Thus the other SCCs are zero singleton matrices. The characteristic polynomial of full A has one simple root −4, with all other roots either zero or algebraic units as just described. Accordingly C has a simple zero root, and its nonzero eigenvalue product is, up to sign, the sum of its principal order m−1 minors. For each irreducible unit polynomial f of A, f(−4)≡f(0)≡1 mod 2, while each zero root of A gives eigenvalue 4 in C. It follows that this nonzero product has 2-adic valuation at most 2(m−1). All of the principal minors in the sum are divisible by N² because h≥3 and s=1. Therefore 2(q+2)≤2(m−1). But m=e+1−p=q+2 by the singleton tuple, a contradiction. This completes the nullity-one exclusion, including q=30,33 as isolated values and every q≥34.

## 2. Nullity two and the improved plateau

Assume E≤3L−1 and s=2. The Gram rank bound on all of A implies E−rank A>2(16−1−2)=26, so rank A≤E−27. Let R=E−32 and J=C A³. Since im(A) contains ker C, rank J≤rank A−2. Therefore under E≤47, r=rank J≤18 and R≤15, and under E≤41 we also have R≤9. The torsion-transfer argument of [the second note](High-Precision-Extensions.md) with j=3, valid for all q here, gives
```math
 (q-4)\ln2\le\ln|\mathrm{Tor}(\mathrm{coker}\ J)|.
```
(The left side is the contribution of at least one nonzero N-divisible Smith factor.)

The same note bounds the latter logarithm by r[ln(4+z)+3ln z], where z=sqrt(R/r); if r=0 the torsion order is 1 and the contradiction is immediate. Apply the elementary tangents ln(4+z)≤ln5+(z²−1)/10 and ln z≤(z²−1)/2 to obtain
```math
 \ln|\mathrm{Tor}(\mathrm{coker}\ J)|
 \le (8/5)R+(\ln5-8/5)r .
```
Using ln5<1.61 and ln2>.6931, for q=27 or 28 the right side is less than or equal to 14.58, whereas the left exceeds 15.94. For q≥39 it is less than or equal to 24.18, whereas the left exceeds 24.25. These contradictions close the nullity-two case at q=27,28 and q≥39. All numerical comparisons are exact rational certificates.

The elementary scalar argument above proves the plateau at q≥39 directly. The next section improves 39 to 37.

The case s=0 is handled by Yeo's nonsingular theorem; s≥3 already pays at least 48. Together with Section 1 this proves the new full t=14 lower bound for q=27,28. It does not exclude the nullity-two case at q=29,…,34.

## 3. Improving the plateau to q≥37

We refine the Gram rank cost in singular strongly connected blocks. Keep d=4, and use the two-log function g of Section 2 of [the second note](High-Precision-Extensions.md), with constants a₀,c₀. Denote by W the block energy minus rank, by P the product of the positive Gram eigenvalues, and by D₁ the product of |x−1| over positive nonunit Gram eigenvalues. The product integrality argument gives P,D₁≥1 and
```math
 W=\sum g(x)+a_0\ln P+c_0\ln D_1 .
```
In fact a₀ln4=1/2+(ln2)/2>.8465, g(16)>13.007, and g'(x)>.95 at x≥16. For x>1 nonunit one has g(x)>.1465: write y=x−1. If y≥1/7 use ln x≤y and ln y≤y−1, which give g(x)≥(1−a₀−c₀)y+c₀>.11+.278/7>.1465. If 0<y<1/7 then g(x)≥(1−a₀)y−c₀ ln y> .11 ln7>.1465. All constants follow from the rational comparisons in the script; for g(16) specifically use c₀>.11 and ln(16/15)>2/31.

**Rank cost lemma.** A singular strongly connected block with real nullity one has W≥15, and one with real nullity at least two has W≥28. As before all its rows and columns are nonzero. If the block has deficient rank, the exchange-basis count gives P≥4. If it has full rank and nullity s_B of 4I+A_B, the characteristic polynomial of A_B has at least s_B roots −4; hence P=det(A_B)²≥4^(2s_B). For W=14 when s_B=1, or W=27 when s_B=2, the bound ln P≤s_B ln16+W−15s_B (apply ln x≤x−1 to all other positive Gram eigenvalues and ln x−x decreasing for x≥16) rules out full rank. The earlier integer Gram estimate rules out W<14, respectively W<27. If s_B≥3 that earlier estimate already exceeds 27. Thus in the two remaining cases P≥4.

For W=14 and s_B=1, choose a top Gram eigenvalue x=16+δ. The preceding g bounds imply δ<.16 and every other nonunit positive Gram eigenvalue y is less than 1: the residual g budget is at most 14−13.007−.8465=.1465. The sum of their deficits 1−y is 1+δ. If there are m≥3 such eigenvalues, D₁≤15.16(1.16/m)^m<1, by arithmetic–geometric mean; impossible. If m≤1 the deficit sum cannot be at least 1. Thus m=2. Their product is at least 4/x by P≥4, whereas their sum is 17−x. Hence x(17−x)^2≥16. For 16≤x<16.16 the left side is at most 16, with equality only at x=16. Equality forces both other roots to be 1/2, impossible for algebraic integers. This proves W≥15.

For W=27 and s_B=2 take two top eigenvalues x_1,x_2≥16 with sum 32+δ. The residual g budget is at most 27−2(13.007)−.8465=.1395, giving δ<.15 and all remaining nonunit positive Gram eigenvalues y<1. Their deficits sum to 3+δ. If there are m≥7, then D₁≤(15.15)^2(3.15/m)^m<1, impossible. If m≤3, the deficit sum is impossible. For m=4 or 5, P≤(16.075)^2(1−3/m)^m<4 (the bound is increasing in m), contradicting P≥4. If m=6, then
```math
 P\le (16+\delta/2)^2((3-\delta)/6)^6\le4
```
with equality only at δ=0; this follows at once by writing the ratio to 4 as (1+δ/32)^2(1−δ/3)^6. Again equality forces all six remaining roots equal to 1/2. Thus W=27 is impossible. This proves the lemma.

For the whole matrix in the s=2, E≤47 case, the sum of diagonal SCC nullities is at least two by block triangularity. The sum of diagonal SCC rank costs is at most the full rank cost, by rank subadditivity and the off-diagonal energies. If two SCCs are singular their combined cost is at least 30; if one has nullity at least two its cost is at least 28. Thus E−rank A≥28 and rank A≤19.

**Characteristic budget.** Schur triangularization and E≤47 imply the algebraic multiplicity of −4 is exactly two (three cost at least 48). Let a=2. Remove its generalized eigenspace by taking the quotient of the saturated invariant integer lattice, as in the normal-residual proof of [the third note](Precision-Interpolation.md). The quotient C' is nonsingular with at least one Smith factor divisible by N, because removing the a-dimensional block of a feasible lift lowers its attainable defect by at most a. The quotient of A is denoted X. On its generalized zero eigenspace lattice of dimension z₀, X is nilpotent of rank J₀ and C₀=4I+X₀ has determinant 4^z₀. There is an exact sequence 0→G₀→G'→G''→0 of finite cokernel groups for this block, the quotient C', and the final quotient, respectively; injectivity follows from nonsingularity on the final quotient. Since G₀[4] injects into G'[4], |4G'| divides |4G₀||G''|. The Smith form of X₀ gives |G₀/4G₀|=|coker(X₀ mod 4)|≥4^(z₀−J₀), so |4G₀|≤4^J₀. Thus
```math
 q\le 2J_0+v_2(|\det C''|).
```

From the remaining characteristic factors of X discard those with odd constant term (their value at −4 is odd). The m remaining nonzero eigenvalues λ have product |λ|²≥1 and product |λ−1|≥1, since both are absolute nonzero integer polynomial evaluations (with complex conjugate roots included). They are not 1. Schur triangularization gives sum |λ|²≤E−32≤15, whence m≤15. If m=0 their determinant contribution is 1. Otherwise, using sum |λ−1|²≥m and the identity
```math
 |4+\lambda|^2=20+5|\lambda|^2-4|\lambda-1|^2,
```
arithmetic–geometric mean yields
```math
 \prod|4+\lambda|\le (16+75/m)^{m/2}\le
 4^m(21/16)^{15/2}<4^m\cdot8.
```
The middle inequality uses monotonicity of (1+c/m)^m for c>0; the last is exactly 21^15<64·16^15. Therefore v₂(|det C''|)≤2m+2. Finally J₀+m≤rank X=rank A−2 (rank adds on generalized eigenspaces), so q≤2rank X+2≤36. This contradicts q≥37. Together with the earlier nullity-one filter at q≥34 and the other real nullities, this proves F_3=48 for all q≥37, uniformly in dimension.

## 4. The last two plateau values q=35 and q=36

In the nullity-two case under E≤47, the characteristic budget of Section 3 gives q≤2(rank A−2)+2. Consequently q≥35 forces rank A≥19. The rank cost bound E−rank A≥28 forces E=47, rank A=19, and rank cost W=28. Thus there is exactly one singular SCC B with nullity two, with W_B=28, and every other SCC has energy equal to rank. On each of the latter blocks rank≤number of nonzero entries≤energy, so equality forces entries 0,±1 and no two nonzero entries sharing a row or column; otherwise rank is strictly less than the number of entries. Such a partial signed permutation has only zero eigenvalues and roots of unity. Its nonzero eigenvalue factors have odd constant terms and contribute zero to the 2-primary characteristic budget.

Suppose some remaining irreducible factor f of the characteristic polynomial of the quotient X has v₂(f(−4))≥2. Then 4 divides f(0), so the product of the absolute values of its m (nonzero) roots is at least 4. The roots must come from B, counted with multiplicity, since other diagonal SCC blocks contribute only units or zero. Together with the two eigenvalues −4 of A_B these m+2 eigenvalues have product of squared absolute values at least 4096. By applying the spectral radius bound to the (m+2)-th exterior power, the product H of the top m+2 positive squared singular values of A_B is at least 4096.

Write r=rank A_B−2≤17; its energy is r+30 (because W_B=28), and at least two top squared singular values are ≥16. There can be at most 15 roots in this orbit since their product of squared moduli is ≥1, and Schur's energy bound leaves at most 15 energy after the two roots −4. For fixed H, the sum of the top m+2 squared singular values is at least
```math
 32+m(H/256)^{1/m}.
```
Indeed if the product of the first two is p≥256, their sum is at least 2sqrt(p) and the remaining m values sum to at least m(H/p)^(1/m). The product H is at most 256(15/m)^m by maximizing the product at fixed sum ≤47 with the first two constrained to be at least 16 (the unconstrained equal value for m+2 variables is below 16). Equivalently, optimize the first-two sum T≥32 in (T/2)^2((47−T)/m)^m; it decreases there. Hence (H/256)^(1/m)≤15/m<16, and the derivative of 2sqrt(p)+m(H/p)^(1/m) with respect to ln p is nonnegative on p≥256. Its minimum is at p=256, giving the asserted sum bound.

If r=m this sum already contradicts the total energy r+30 since H≥4096. Otherwise the product P_B of all positive squared singular values is bounded by
```math
 H\left(\frac{r-2-m(H/256)^{1/m}}{r-m}\right)^{r-m}.
```
A nonpositive numerator already rules out the block. For positive numerator write y=(H/256)^(1/m)>1, H=256y^m. The log derivative with respect to y has the sign of r−2−ry<0. Consequently the bound is largest at H=4096. For this H, as r increases, the parenthesized power is of the form (1−D/(r−m))^(r−m), D=2+m(16^(1/m)−1)>0, which increases on r−m>D. Since r≤17, finally
```math
 P_B\le4096\left(\frac{15-m16^{1/m}}{17-m}\right)^{17-m}.
```
For every integer 1≤m≤15 the numerator is either nonpositive or this upper bound is strictly below 2; the companion exact rational script certifies this using an integer lower bound on the m-th root of 16 (no floating-point root). But P_B≥4 by the nonzero row/column exchange-basis count if the rank is deficient, and P_B≥256 by its two eigenvalues −4 if it is full rank. Contradiction.

Thus all of the remaining nonzero irreducible characteristic factors contribute at most one to the 2-adic valuation (counting multiplicity). If m_all is the total number of nonzero eigenvalues of X including multiplicity, the characteristic budget now gives q≤2J₀+m_all≤2(rank A−2)≤34. This contradicts q≥35. All other nullity cases were already excluded above, so F_3=48 for every q≥35 and n≥3. This remains a sufficient threshold, not a proof that q=35 is minimal.

## Reproduction and limitations

[Exact finite filter and rational checks](evidence/three_drop_refinement.py) verify the tuple counts and scalar comparisons. [Lean finite filter](high-precision-lean/HighPrecisionFiniteFilter.lean) proves the singleton/no-tuple implication conditional on the necessary integer inequalities; [Lean torsion scalar estimate](high-precision-lean/TorsionScalar.lean) verifies the general scalar maximization from the earlier saturation argument, not the torsion-group or singular-value steps. The combined replay details are in [verification scope](VERIFICATION.md). This work does not assert a solved full conjecture, nor that q=39 is the best possible plateau threshold.
