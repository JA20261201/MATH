# Higher-power torsion transfer and bounded zero-primary nilpotency saturation

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Standalone written proof using the [exact scalar certificate](Q35-Normalized-Spectral.md), whose independent V8 and native replay processed 9,565 nodes (4,783 terminal, 4,782 splits, zero unresolved). This is a global matrix **subclass** theorem, not unrestricted q35/q32, and not end-to-end Lean. No claim of carrying the subclass through arbitrary SCC coupling is made.

## 1. Model and statement

Let b≥1 be integral, d=2^b, q≥1, N=d·2^q. Let A be an integral square n×n matrix, C=dI+A, E=||A||_F², and h the number of Smith factors of C divisible by N (including zero factors). A lift C+NK with integral K can have real nullity at most h, and exactly h is attainable by Smith form. Thus E≥d²h implies the rank-drop lower bound E≥d²k for a prescribed deficit k≤h.

Write a for the algebraic multiplicity of the eigenvalue −d of A. Let L0=ker_Q A^n be its rational generalized zero primary subspace. For integer j≥1 let J_j=rank(A^j|L0). The hypothesis “zero-primary nilpotency index ≤j” means precisely J_j=0; it includes L0={0}.

Assume a valid scalar/spectral bound has been established for the product f of even-constant irreducible monic factors of the characteristic polynomial after excluding the 0 and −d primary factors (multiplicities included):
ln |f(−d)| + α ln|f(0)|² ≤ β X,
where α≥0, c=β/ln2>0, and X is the sum of squared moduli of its roots. The convention f=1 gives zero logs and X=0.

**Theorem.** If J_j=0, q'=q−(j−1)b≥b and q'+2bα≥d²c, then E≥d²h. If the last comparison is strict, equality for a prescribed rank deficit k and n≥k occurs precisely at A=−dP with P a rank-k orthogonal projection and dP integral. No normality, Gram invariance, real-spectrum, or semisimplicity assumption on −d is needed.

At d=4 the audited coefficient α=69/50, β=1439/1000 gives the strict sufficient integer threshold

q ≥ 28+2(j−1).

In particular j=1 (semisimple zero, q≥28), j=2 (q≥30), j=3 (q≥32, ideal cutoff), and j=4 (q≥34). These are sufficient not minimal thresholds. At j≥5 the new bound may be weaker than the already established unrestricted d4 threshold q≥36.

## 2. Primary quotients and high factors in a finite cokernel

For a rational A-invariant subspace W, W∩Z^n is a saturated free sublattice: if kx belongs to it for nonzero integer k and x∈Z^n, then x∈W, so x is in the sublattice. A saturated sublattice of a finite-rank free lattice extends to an integral basis (equivalently its quotient is torsion-free and hence free). Induced quotient matrices are integral. Rationality of the appropriate generalized primary spaces follows by taking kernels of powers of the rational polynomials A and A+dI.

Schur triangularization over C gives E≥d²a. If a≥h the desired lower bound is immediate. Otherwise H=h−a>0. Quotient the saturated generalized −d lattice W_−=ker_Q(A+dI)^n by an integral basis respecting it; write induced matrices A', C'=dI+A'. Then C' is nonsingular and dimension n−a. Reduction modulo N carries image(C mod N) onto image(C' mod N), because the quotient map is surjective and intertwines C and C'. The minimal number of generators of image(C mod N) is n−h, by Smith form: its nonzero diagonal cyclic image factors are nontrivial 2-groups. For any finite abelian 2-group this number equals dim_F₂(G/2G), hence cannot increase under quotient. Therefore C' has at least H high finite Smith factors divisible by N.

Now remove the saturated generalized zero-primary lattice of A'. On it the integer matrix N0 is nilpotent, of dimension z and with rank powers rank N0^j=J_j, since quotienting away the distinct −d primary leaves the zero-primary Jordan structure unchanged (primary decomposition for coprime rational polynomial factors). On the further quotient let A'' be the integer induced matrix, with no eigenvalues 0 or −d, and C''=dI+A'' nonsingular. All residual eigenvalues retain their original multiplicities. We have a short exact sequence of finite abelian groups
0 → G0=coker(dI+N0) → G'=coker C' → G''=coker C'' → 0.

For the injection: if a vector from the saturated zero lattice is the C'-image of an integral vector, the latter projects to ker C''=0, hence belongs to the same lattice and the vector is an image under dI+N0. Surjectivity and exactness at G' follow by lifting representatives in the quotient. We now write G0,G',G'' for their 2-primary groups; passing to primary subgroups preserves exactness. G0 was already 2-primary because det(dI+N0)=d^z.

## 3. Higher powers of d on the nilpotent block

Let W_j=im_Q N0^j, and L_j=W_j∩Z^z. It is saturated and N0-invariant, with rank J_j. In G0 the induced endomorphism N0 is well defined because N0 commutes with dI+N0; multiplication by d equals −N0 since (dI+N0)x represents zero. Consequently d^jG0 is contained in the image of L_j into G0.

That image has order exactly d^{J_j}. Indeed if (dI+N0)w belongs to L_j for integral w, then its quotient modulo L_j is zero, so w projects to zero because dI+the induced nilpotent N0 is injective over Q on the quotient. Hence L_j∩(dI+N0)Z^z=(dI+N0)L_j. Its image is L_j/(dI+N0)L_j, of order d^{J_j} since the restriction N0|W_j is nilpotent. We obtain

|d^j G0| ≤ d^{J_j}.   (3.1)

In the bounded-nilpotency hypothesis J_j=0, this says d^jG0=0 as a subgroup (cardinality 1). Notice that the proof did not identify d^jG0 with the whole image of the saturated L_j; only inclusion is needed.

## 4. Truncated subgroup and norm-aware valuation charge

In G' select exactly H cyclic invariant summands of exponent at least b+q; cap each by taking its cyclic subgroup of order 2^{b+q}. Their direct sum G embeds in G'. Put K=G∩G0, Q=G/K. By the preceding exact sequence Q embeds in G''. Let D=d^jG/d^jK. The natural map Q→D is well defined and surjective (if representatives differ by K, their d^j multiples differ by d^jK). D has exponent at most 2^{q'} with q'=q−(j−1)b≥b, because d^jG has that exponent. Its order satisfies
L:=log₂|d^jG|=q'H=log₂|d^jK|+log₂|D|.

By (3.1), |d^jK|≤d^{J_j}, and since D is a quotient of Q≤G'', log₂|D|≤ν₂|det C''|. Thus
L≤b J_j+ν₂|det C''|.   (4.1)

For each cyclic factor of D with exponent w (integer 0≤w≤q'), we have w≤(q'/b)min(w,b) (uses q'≥b). Summing gives log₂|D|≤(q'/b)log₂|D/dD|. The surjection Q→D induces a surjection Q/dQ→D/dD. For a finite abelian group |Q/dQ|=|Q[d]|, and Q[d] embeds in G''[d]; hence |D/dD|≤|G''/dG''|. Odd primary summands would not affect the latter quotient, because d is a power of 2. By Smith form and C''≡A'' mod d, G''/dG'' agrees with the cokernel of A'' mod d, whose order is a power of 2 with logarithm ≤ν₂|det A''| (sum of min(b,valuation) of nonzero Smith factors). Therefore
L≤b J_j+(q'/b)ν₂|det A''|.   (4.2)

These inequalities do not assume d^jG∩G0=d^jK. No assertion (4.2) with the factor q'/b is made when q'<b; if needed in that range one can use max(1,q'/b) instead, but that is not used here.

Let f be as in the theorem, formed by taking every monic irreducible even-constant factor of the monic integer characteristic polynomial of A'', with its multiplicity. Integer factorization follows from Gauss's lemma. Odd-constant factors are odd at both 0 and −d (d even), so write
α₂=ν₂|f(0)|=ν₂|det A''|, v₂=ν₂|f(−d)|=ν₂|det C''|.
Both evaluations nonzero because 0 and −d primary factors have been removed.

The spectral inequality yields v₂+2αα₂≤c X, because each absolute nonzero integer is at least its 2-adic part in magnitude. Schur on the **original** A gives X≤E−d²a=:R' even without orthogonal primary decomposition. Combining (4.1),(4.2) yields
(1+2bα/q')L ≤ c X+(b+2b²α/q')J_j.

For J_j=0 and L=q'H this is
(q'+2bα)H ≤ c X≤c(E−d²a).
The stated threshold q'+2bα≥d²c then gives E≥d²a+d²H=d²h. This proves the theorem.

## 5. Exact d4 constants from the audited scalar certificate

The actual pointwise inequality is
ln|4+z| + (69/50) ln|z|²
 + (803/10000) ln|Φ1(z)|²
 + (129/10000) ln|Φ4(z)|²
 + (466/10000) ln|Φ6(z)|²
 + (171/10000) ln|Φ10(z)|²
 + (69/10000) ln|Φ14(z)|²
 ≤ (1439/1000)|z|².

Here the monic cyclotomic polynomials are Φ1=z−1, Φ4=z²+1, Φ6=z²−z+1, Φ10=z⁴−z³+z²−z+1, Φ14=z⁶−z⁵+z⁴−z³+z²−z+1. The inequality holds away from displayed polynomial zeros. Its independent exact BigInt outward interval certificate ([source](evidence/q35-normalized-auxiliary.js), [native log](evidence/q35-normalized-auxiliary.log)) exhausts the compact region (9,565 nodes, 4,783 terminal, 4,782 splits, left 0) and checks both elementary tails. The coefficient is the actual certificate value α=69/50 and β=1439/1000, not a fitted approximation. The linked checker is reproducible; the certificate is not merely a numerical LP fit.

All retained even-constant irreducible factors of f avoid roots 0 and −4 by primary removal, and avoid every displayed Φ because each is monic irreducible with odd constant. Hence |f(0)|, |f(−4)| and |Res(f,Φ_m)| are nonzero positive magnitudes of integers. Summing pointwise over the roots of f, each cyclotomic log sum is ln|Res(f,Φ_m)|²≥0; coefficients positive. Dropping these terms gives precisely ln|f(−4)|+α ln|f(0)|²≤β X, with the claimed α,β. The f=1 convention is harmless.

The strict arithmetic threshold is
(28+4·69/50)ln2 > 16·1439/1000.
Indeed ln2>6931/10000 (elementary positive atanh series, independently checked in the scalar certificate). Cross multiplication at denominator 500000 gives 11,616,356 > 11,512,000, exact. Thus whenever q'=q−2(j−1)≥28, q'+2bα>16c for b=2, d=4, and also q'≥b. This establishes q≥28+2(j−1) without floating comparisons.

For an analogous elementary coefficient at any d, α=ln d and c=(1/2)log₂(d²+d+1) are previously proved in the norm-aware truncated torsion theorem via AMGM and concavity, but the d4 numbers above specifically use the sharper audited scalar.

## 6. Equality and scope

Diagonal deletion A=−d diag(1,...,1,0,...,0) with k ones has zero-primary restriction identically zero, so J_j=0 for every j≥1. C=d(I−P) has actual nullity k and gives an admissible lift with K=0, E=d²k. Therefore the stated lower bound is sharp for each n≥k within the subclass.

If q'+2bα>d²c and a<h, Section 4 actually gives E>d²h. Consequently equality E=d²k with h≥k in the strict ranges can occur only when a≥h. Then E≥d²a≥d²h≥d²k forces a=h=k and equality in Schur energy. This entails all other eigenvalues zero and all off-diagonal Schur entries zero, so A is normal with real spectrum {−d,0}; since A is real, it equals −dP for an orthogonal projection P, and dP is integral. Conversely any such projection with rank k has energy d²k and zero-primary restriction zero. Its C=d(I−P) obeys C²=dC; all nonzero Smith factors divide d, since for a torsion representative x∈im_Q C∩Z^n we have Cx=dx, so d kills the class. Thus h=k for q≥1 (or directly, its lift K=0 meets the required rank).

Bounded zero-primary nilpotency index is a global condition and may fail after directed cross-block coupling. The argument does not yield arbitrary SCC composition at the same q; it controls the d^j-capped torsion, whereas the earlier SCC theorem uses cumulative d-capped length. No unrestricted q35, q32, or general ideal threshold theorem is claimed. Independent mathematical cross-review passed.
