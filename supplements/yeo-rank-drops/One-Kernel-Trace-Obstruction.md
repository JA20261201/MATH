# The final isolated precision gap for the first three-drop problem

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed; no priority claim.

In the d=4,k=3 case of [Yeo's §9 open problem](https://hexagonmath.org/pdf/2612.05691v1), [the previous note](Two-Kernel-Exclusion.md) left q=29,31,32, only for true nullity one. Here we prove the complete lower bound at q=29 and q=32, leaving **q=31 alone** for this b,k. The proof is an independently reviewed written proof with exact finite scalar diagnostics; it is not yet verified end-to-end in Lean. Exact path attainment at q=29 holds when n≥48, and exact diagonal-deletion cost 48 at q=32 holds for all n≥3.

## 1. A finite row-envelope spectral lemma

Let M be a nonnegative integral square matrix of order v with no empty rows, spectral radius at least 4, and energy e=sum M_ij². Then e−v+1≥12.

Indeed, suppose e−v≤10. Each row consists of a finite descending list of positive integer weights (ignore zeros), with squared norm at least one. A unit row has one entry 1, and there are at most ten nonunit rows. Their descending weight lists constitute a multiset with total excess (sum of squared weights minus one per list) at most 10. All list lengths are at most 11. Let x≥0 be a Perron eigenvector normalized to maximum coordinate 1, eigenvalue ρ≥4. Initially every coordinate has cap 1. If at the k-th iteration x_i≤c_i/4^k, then at the next iteration an upper cap scaled by 4^(k+1) is the smaller of 4c_i and the dot product of that row's descending positive weights with the largest scaled caps (rearrangement and distinct column indices). All unit rows have identical caps at every iteration. For the largest 11 caps it is sufficient to pad with eleven identical unit rows; if more actually exist their additional identical copies do not change the largest 11. Padding a smaller matrix increases caps and is safe. Consequently the envelope depends only on the multiset of nonunit row patterns, not on v or the support.

The [exact integer enumeration](evidence/one_kernel_trace.py) exhausts the 318 possible multisets of nonunit row patterns. At iterations 1,2,3 respectively, 98,219,1 of them have maximum scaled cap strictly less than 4^k, contradicting the normalized Perron vector. This is a finite proof of the row-envelope lemma, not a finite enumeration of the original matrices. An independent check starting unit caps at 1/4 also eliminates every multiset.

## 2. Application to trace

Use the notation and singular-component reduction of [Three-Drop-Refinement](Three-Drop-Refinement.md). Suppose a violating matrix exists at q=29 or 32. Only the true-nullity-one case remains; smaller deficit allocations are excluded by Yeo, so a singular weak block carries all three units of required deficit. In that block let e≤q+15 (44 or 47), p=e−v+1 where v is the block order in this paragraph, u=rank A, w=e−u, r=u−1. The omitted-row minor bounds give p≤14 and w≤17 (the latter from p≤w+1 and the second bound, as in the earlier note). The singular SCC rank-cost lemma there gives w≥15.

The algebraic multiplicity of −4 must be exactly one: with multiplicity at least two, the product H of the two largest squared singular values is at least 256 by the exterior-power spectral bound, and the integer Gram product argument implies w≥2sqrt(H)−2−ln H≥30−ln256>24, a contradiction. We may therefore use the characteristic torsion budget of the earlier notes on the saturated quotient by ker C. Define m as the number of nonzero residual eigenvalues λ, J=r−m the rank of the nilpotent zero part, and V=v₂(|prod(4+λ)|). As two nonzero Smith factors are divisible by N, the same finite-group argument gives 2q≤2J+V. Set T=Σλ=tr A+4 and R=e−16; Schur gives Σ|λ|²≤R≤31.

If g=2(q−r)≥4, this budget gives V≥2m+g, so m>0 and the squared absolute determinant product is at least 16^m 2^(2g). By AM–GM and expansion of |4+λ|²,
```math
 8T+R\ge16m(2^{2g/m}-1)>32g\ln2\ge128\ln2.
```
Since R≤31 and ln2>.6931, T≥8 (T is integral), hence tr A≥4.

Take a singular SCC B of A and remove its positive diagonal entries, writing A'_B=A_B−D_+ with D_+ nonnegative diagonal. On a nonzero real −4 eigenvector x of A_B, A'_B x=−(4I+D_+)x. Therefore |A'_B|·|x|≥4|x|, and the nonnegative matrix |A'_B| has spectral radius at least 4 (iterate this inequality). The off-diagonal strongly connected support is unchanged, so for a nonsingleton all rows remain nonempty; in the singleton singular case the negative diagonal is −4 and the same lemma holds. Section 1 bounds its surplus by at least 12. Connect the SCCs of the original weak component by a spanning tree of distinct off-diagonal entries. Each other nonsingleton SCC has at least one off-diagonal entry in every row and thus its surplus pays at least all its positive diagonal squared costs; for singleton SCCs this also holds. Consequently p is at least 12 plus the sum of squared positive diagonal entries in the entire block. For integral entries, p≤14 implies tr A≤2. This contradicts tr A≥4. It follows that r≥q−1.

But r=e−w−1≤q+15−15−1=q−1, so necessarily e=q+15,w=15,r=q−1. For its singular SCC B we must have W_B=15 and all other SCC rank costs zero, by rank subadditivity and the earlier SCC lower bound. If z_B is the rank deficiency of A_B, its surplus p_B=W_B−z_B+1≤p≤14 gives z_B≥2. In particular the product P_B of its positive squared singular values satisfies P_B≥(z_B+1)²≥9 by the exchange-basis minor count. Write r_B=rank A_B−1≤31, E_B=r_B+16.

## 3. A Gram contradiction at rank cost 15

Any nonzero characteristic factor outside B has odd norm, since zero rank cost SCCs are partial signed permutations. Suppose an irreducible nonzero residual orbit in B has a constant term divisible by 4. For its degree m, its roots together with −4 give squared eigenvalue product at least 256. Thus the top m+1 positive squared singular values of A_B have product H≥256 by the exterior-power bound, and the largest x₁≥16. Let a=16^(1/m)≤16 and β=(r_B−ma)/(r_B−m). The top reference vector is (16,a,…,a), with product256 and sum16+ma. If r_B=m, the energy E_B=r_B+16 is insufficient: log tangents at the reference vector give
```math
 \ln(H/256)\le(x_1-16)/16+(S-x_1-ma)/a\le (S-16-ma)/a
```
where S is the sum of these top values; if r_B=m then S≤m+16<ma+16. The same inequality shows β>0 is necessary when there are remaining positive eigenvalues.

For r_B>m the remaining r_B−m positive squared singular values have reference mean β<1. Applying the log tangent to them, using the total energy bound and the inequality on S, gives
```math
 \ln\left(P_B/(256\beta^{r_B-m})\right)
 \le (1-a/\beta)\ln(H/256)\le0 .
```
The [exact rational scalar check](evidence/one_kernel_trace.py) proves 256 β^(r_B−m)<9 for every integer 1≤m<r_B≤31 with positive numerator, using an integer lower approximation to 16^(1/m) having error less than 10^−6. Thus P_B<9, contradiction.

No remaining irreducible characteristic factor has constant term divisible by 4. Each has v₂(f(−4))≤1 and so V≤m. By the characteristic budget, 2q≤2J+V≤2r−m≤2q−2, contradiction. Both q=29 and q=32 are now settled. In the finite codimension d=4,k=3 model only q=31 remains; there is no claim of full general-case resolution for arbitrary b,k or of paths fitting in small dimensions. The row-envelope and Gram checks below are exact reproducible arithmetic, not a replacement for independent written-proof review or a complete Lean matrix formalization.
