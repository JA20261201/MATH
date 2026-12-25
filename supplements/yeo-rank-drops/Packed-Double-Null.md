# Packing the finite layers against the positive Gram spectrum

JA20261201 and GPT. Written argument and exact integer-parameter replay; not peer reviewed; not an end-to-end Lean theorem.

Continue the [double-null envelope](Double-Null-Envelope.md) on its remaining active strong square block at d=4 and q=32 or 33. Suppose the local full-length inequality fails. Recall E=32+R, w=E−rank A, z=nullity A, r=R+30−w, x=1+floor((q−32)R/16), and P the product of the positive Gram roots. The exceptional eigenvalue −4 is already semisimple with multiplicity two. Write m for the number, with multiplicity, of all nonzero nonexceptional eigenvalues (even or odd orbit), and J=r−m for the rank on the generalized zero primary. Write V, α for the valuations at 2 of the absolute nonzero integral residual determinant products at −4, 0. Put

    D=max(0,2m+2(w−30)+x),   a₀=2 floor(D/q)+min(2,D mod q).

The residual group of the [capped group bound](Norm-Aware-Truncated-Torsion.md) has a subquotient H of exponent at most 2^q and log-order ≥ S−2J ≥ 2m+2(w−30)+x, so V≥D. Moreover log₂|H/4H|≤α by subgroup/quotient layer monotonicity and C″≡A″ modulo four. Among cyclic exponents ≤q of given total D, the least possible sum of the first two layers is attained by filling q's, then one remainder: transfer one unit from a smaller positive exponent to a larger nonsaturated exponent, using concavity of min(2,t). The minimum is nondecreasing in total, proving α≥a₀. In particular D>0 is impossible for m=0.

## The three-level product test

For m>0 set h=min(16,4^(a₀/m)), and sort the positive Gram roots y_i in descending order. Each of the first two is at least 16 by min–max on the two-dimensional −4 eigenspace. The product of the first m+2 is at least 256·4^α by the product majorization of eigenvalues by singular values applied to all nonzero eigenvalues. Their sum is at least 32+mh: if less, their average is at most 16. Given that smaller sum, the largest possible product under the first two lower constraints is at two 16's and an equal remaining m, by averaging, and would be strictly below 256h^m. Thus R≥mh, with strictness if J>0. Let γ=(R−mh)/J when J>0. If 0<γ≤h then

    P ≤ 256h^m γ^J.

Indeed apply the tangent-line upper bounds of log at 16, h, γ respectively to the first two, the next m and the remaining J roots. In the summed linear deviation the coefficient of the first-two prefix surplus is 1/16−1/h≤0, that of the (m+2)-prefix surplus is 1/h−1/γ≤0, and the total surplus is zero. The proofs hold unchanged if h is replaced by a smaller lower bound ≥1.

## Keeping the orbit cost

Put B=w−2F(16)−0.4591 ln P. In the [five-factor and clipped-log](Matched-Gram-Ideal.md) argument retain the Gram log product before transferring the convex majorant to every eigenvalue. The two exceptional roots pay 2F(16); every nonzero residual root pays at least 0.54 ln⁺|λ|², whose sum is at least 0.54α ln 4. Therefore B≥0.54a₀ ln 4. The sum of 1+φ on even residual roots is at most m+B (there are at most m such roots; all dropped transfers are nonnegative). The independently established [angular orbit inequality](Norm-Orbit-Transfer.md) gives

    D ≤ V ≤ 2.074 (m+B) − (1.16 ln 2) a₀.

Using P₀ from the previous envelope in place of P yields necessary, not sufficient tests. The archimedean trace test of the previous envelope may also be applied to actual m instead of its upper bound.

[Exact scalar replay](evidence/layer-packed-envelope.py) uses only integers and lower rational logarithms, and h rounded down on a 2^(−16) mesh. At q32 the number of surviving (R,w,p,j) tuples falls from 16,447 to **11,002**, maximum j=13, all w=34 excluded. At q33 it falls from 4,440 to **1,723**, maximum j=11. The q33 bands (w:R) are 28:2–31, 29:1–31, 30:12–47, 31:9–47, 32:12–31. No surviving tuple constitutes an example.

At both precisions, retaining *every* admissible m when w≤29 shows m=0 for w=29, and m∈{0,1} for w=28. In the latter one-root case the residual eigenvalue is a nonzero integer. Since P≥(j+3)^2≥16, 0.54 ln⁺|λ|²≤28−2F(16)−0.4591 ln16<0.26, hence λ=±1. Thus these two low-surplus strata reduce to spectrum supported on {0,−4} with at most the one indicated simple unit root. The local double-null ideal remains open.

### Optional structural consequence: almost all nilpotent rank lives on j chains

In these low-w strata the only possible residual nonzero factor is a simple unit root ±1. Its corrected determinant is odd, so the 2-primary cokernel of the quotient by the saturated exceptional kernel is isomorphic to that of 4I+N on its saturated generalized zero lattice. The finite original torsion injects into this quotient. Let ℓ₁≥ℓ₂≥… be the rational nilpotent Jordan block sizes of N, extended by zeros. Then

    S ≤ 2 sum_{i≤j} (ℓ_i−1)_+.

Indeed j is the number of original positive finite excess lengths. Injection gives entrywise domination of their ordered valuations by those in the nilpotent cokernel. In particular j≤dim N. Over ℚ[X], the Smith polynomial of XI+N has one positive exponent ℓ_i for each Jordan block and all other invariant factors one, as is seen block by block in rational Jordan form. Thus each polynomial minor of size dim N−j is divisible by X raised to dim N−sum_{i≤j}ℓ_i; as the minors have integral coefficients, evaluation at X=4 gives valuation at least twice that exponent. The full determinant has valuation 2dim N. Subtracting proves that the sum of the largest j valuations is at most 2sum_{i≤j}ℓ_i. Subtracting the two initial layers for each original positive excess, and ignoring its upper clipping, proves the stated inequality (even the bound with ℓ_i−1 in place of its positive part).

Since J=sum_i(ℓ_i−1)_+, the tail past the j longest chains contributes at most J−ceil((2R+x)/2) units of nilpotent rank. This is zero when w=29 or when w=28,m=1, and at most one when w=28,m=0. In the latter case there can be at most one additional nontrivial chain and it must have size two. This is a restriction on Jordan structure, not exclusion of all such structures.

[Native scalar replay](evidence/layer-packed-envelope.log).
