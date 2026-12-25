# Total cross-rank lattice discriminant, with split residual energy

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary mathematical lemma, independently audited. It links rank of the **entire** cross block U to the same finite discriminant J already used for the first unfiltered torsion penalty, using no factor depending on s. No unrestricted q34 claim.

Let integral A, d≥2 integer, C=dI+A, K=ker C, P_K its orthogonal projection, V=K⊥ and A=[−dI,U;0,X] in K⊕V. Let R=||U||²+||X||²>0, η=||U||²/R, k=rank U. Put Kc=ker(Uᵀ|K); equivalently K∩ker Cᵀ because (Aᵀ+dI)x=[0;Uᵀx] for x∈K. This is a rational subspace. Write Λ_W=W∩Z^n, D_W=det Λ_W, determinant in its Euclidean span (rank-zero determinant 1). Let J=|d(Λ_K^*/Λ_K)|.

## 1. A rank-k projected lattice, avoiding the full s term

Let H=Λ_K^*∩Kc^⊥, viewed inside K. It is a rank-k lattice dual to the orthogonal projection of Λ_K onto K∩Kc^⊥; hence det H=D_Kc/D_K. In detail, Λ_Kc is primitive in Λ_K, so extend its basis to Λ_K and project the added basis vectors; determinant factorization gives projected lattice covol D_K/D_Kc and taking its dual gives H.

Define H'={x∈H: dx∈Λ_K}. Its index in H is the cardinality J_H of the image of H under x↦dx mod Λ_K into d(Λ_K^*/Λ_K). Thus J_H≤J and det H'=J_H det H. For x∈H', y∈H the pairing d〈x,y〉 is integral. Choose lattice bases of H' and H in the same k-dimensional Euclidean space: the determinant of their mixed pairing matrix scaled by d has absolute value d^k det H' det H, a nonzero integer. Therefore
1≤d^k J_H (det H)^2, hence det H≥d^(−k/2) J_H^(−1/2).
This is valid also at k=0 by empty determinants and J_H=1. Importantly the d exponent is k, not dim K.

## 2. Integral cross-map and volume

For x∈Λ_K, Uᵀ x=(Aᵀ+dI)x∈Z^n (identifying output V in ambient coordinates). The map Uᵀ|K has rational kernel Kc and image lattice UᵀΛ_K of rank k, integral in the ambient Z^n. Its covolume is ≥1 by Cauchy–Binet. By the exact rank-volume lattice formula,
vol_k(U)=vol_k(Uᵀ|K)=det(UᵀΛ_K) D_Kc/D_K≥det H≥(d^k J_H)^(−1/2).
Hence AMGM on its k positive squared singular values gives, for k>0,
k ln(k/(ηR))≤k ln d+ln J_H≤k ln d+ln J.  (A)
For k=0 use left side zero; if η=0 then k=0. This is a different map from the skew restriction on K1 in the earlier D1 proof and therefore involves the total cross rank, not only rank on ker X.

## 3. Split-U tail penalty and shared variables

Set Z0=ker X⊂V, U0=U|Z0, U_E=U|Z0⊥, p=rank U0≤k, ℓ=k−p, η0=||U0||²/R, η_E=η−η0. The identity UUᵀ=U0U0ᵀ+U_E U_Eᵀ and rank-p interlacing imply that the sum of the smallest ℓ positive squared singular values of U is at most η_E R (apply minmax λ_{p+i}(UUᵀ)≤λ_i(U_E U_Eᵀ) and sum). The largest p have sum at most ηR. Their combined sum is exactly ηR. Consequently the product of all k positive squared singular values is at most
(ηR/p)^p(η_E R/ℓ)^ℓ,
with empty factors when p or ℓ is zero. If ℓ>0 necessarily η_E>0. Take min with unrestricted AMGM (ηR/k)^k. Equivalently a sharper product maximum is the two-bin AMGM with actual total ηR: maximize (e0/p)^p(e1/ℓ)^ℓ over e0+e1=ηR, 0≤e1≤η_E R, giving e1=min(η_E R,ℓ ηR/k), with limiting empty cases. These are alternative upper bounds, not additive.

Taking logs and using §2 lower volume gives
p ln(p/(ηR))+ℓ ln(ℓ/(η_E R))≤k ln d+ln J_H≤k ln d+ln J.  (B)
Infinitesimal η_E controls extra cross rank ℓ even if η0 is nonnegligible. For example, if η_E=0 then ℓ=0 exactly. With κ=k/R, p0=p/R, l=ℓ/R, L1=ln det Λ_{K⊕ker X}/R, the audited gluing inequality in [kernel discriminant penalty](Kernel-Discriminant-Torsion-Penalty.md) gives ln J/R≤2L1+2p0 ln d+η0/d². Thus
κ ln(κ/η)≤κ ln d+2L1+2p0 ln d+η0/d²,
p0 ln(p0/η)+l ln(l/η_E)≤(p0+l)ln d+2L1+2p0 ln d+η0/d².  (C)
One can instead use a separately tracked common discriminator I=ln J/R on RHS, giving a stronger constraint if known. These inequalities constrain shared rank and energy variables; do not subtract them as an additional torsion penalty beyond L1.

For direct implementation, convex tangents at fixed κ/η or l/η_E yield linear inequalities avoiding logs of zero. In particular at any fixed ratio ρ≥1, l ln(l/η_E)≥(1+lnρ)l−ρ η_E, valid also η_E=l=0. Combining with (C) and p0 ln(p0/η) lower tangent gives an affine bound. If ρ>d/e, coefficient (1+lnρ−ln d)>0 controls l from above.

## 4. Combination with exact Gram rank surplus

The new independently reviewable Schur resultant note [Gram Schur resultant](Gram-Schur-Resultant-Continuity.md) gives (at d4) r1−R≤1.814m, m≤k. Consequently a q34 near-defect candidate with r1>R must have κ≥(b1−1)/1.814 and obey the common discriminator constraints (C). More refined use m=k−z and exact resultant/Smith charge is possible if z available. A small η_E does not force κ small if p0 already large; no general q34 exclusion follows. This limitation is explicit.

The structural contribution is the mixed pairing determinant on a projected rank-k lattice, replacing a potentially catastrophic d^s denominator by d^k and the actual common discriminant J_H. No multiplication of independent upper bounds, no assumption X is integral, no orthogonality of distinct primary spaces, and no finite computational certificate required.

## 5. A direct affine resource with no extra outer coordinates

Let B=ln J/R and g=(a−s)/R. With 0<λ≤μ and μ>d/e choose log tangents on the largest p0R and remaining (κ−p0)R positive squared singular values of U. Their respective total energies e0,e1 satisfy e0+e1=η and e1≤η−η0. Therefore the summed tangent upper on normalized log product is λη+(μ−λ)(η−η0)−p0(1+lnλ)−(κ−p0)(1+lnμ). Its lower bound from §2 is −κ ln d−B. Rearrangement gives
```math
 (1+\ln\mu-\ln d)\kappa+(\ln\lambda-\ln\mu)p_0-B
 \le \mu\eta-(\mu-\lambda)\eta_0 .
```
The coefficient on κ is positive; replace it with either its lower bound p0 or, when d=4 and b1>1, ((b1−1)+13.186g)/1.814 from §6 of the [Gram Schur proof](Gram-Schur-Resultant-Continuity.md). Both are valid necessary affine rows. Keep actual B or use its gluing upper. Since the chosen λ,μ are fixed positive constants, all variable coefficients admit exact outward intervals. This uses the actual shared energy and common discriminant only once. The rank requirement grows with algebraic defect g; the result does not establish that any entire remaining domain is excluded.
