# Quantitative kernel-discriminant penalty for first unfiltered torsion transfer

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Status: independently audited ordinary mathematical proof and exact point diagnostics, not unrestricted q34 threshold. It exposes a structural cost of violating the rank-bounded class even for nonorthogonal kernels, unlike prior scalar entropy constraints.

Let d=2^b, A integral n×n, C=dI+A, K=ker_Q C (realified), s=dim K. Orthogonal splitting K⊕V=K⊥ writes
A=[−dI,U;0,X].
R=||A||²−d²s, r1=rank X, η=||U||²/R (R>0). Let Z0=ker X inside V, U0=U|Z0, k=rank U0. Kernel of A is K0=ker A, graph of T=U0/d over Z0 because −d kvec+Uv=0. Then K1=K⊕Z0=K+K0=ker(CA), rational.

For any rational subspace W write Λ_W=W∩Z^n, covolume D_W=det Λ_W in its real span; rank0 determinant 1. Denote D0=D_K, D00=D_{K0}, D1=D_{K1}. Every primitive lattice determinant≥1 by Cauchy–Binet integer basis. Let discriminant group D_K^{disc}=Λ_K^*/Λ_K (order D0²). Primitive projection P=P_K satisfies P Z^n=Λ_K^*: inclusion by pairing integer; converse any integral functional on Λ_K extends to Z^n since primitive/saturated extends to lattice basis, hence representable by ambient integer vector projected.

## 1. Rank deficit forces superlattice index (strong form, [published rank bridge](Kernel-Discriminant-Rank-Bridge.md))

M=A+dP has rank r_M=r1+k (its projected V-block is X, and independent extra rank from U0 on ker X) and squared Frobenius R, kills K. Its columns lie in L'=Z^n+dP Z^n. This superlattice has finite index J=[L':Z^n]=|dD_K^{disc}|, since quotient is multiplication-by-d image in Λ_K^*/Λ_K.

Let W=ker M, D_M=detΛ_W. It contains K and for every λ∈Λ_W, dP_K λ=−Aλ is integral. Orthogonal projection P_W Z^n=Λ_W^* by primitivity. Since K⊂W, dP_K factors through P_W. The homomorphism Λ_W^*→L'/Z^n given by dP_K mod Z^n therefore kills Λ_W and is surjective. Consequently J divides D_M²=|Λ_W^*/Λ_W|, so D_M≥√J.

Let Γ=MZ^n, rank-r_M lattice. Its image modulo Z^n is exactly L'/Z^n, because M=A+dP and A integral. Thus [Γ:Γ∩Z^n]=J. Its intersection lattice has covolume ≥1 in its span (integer Plücker minors), hence detΓ≥1/J. Exact rank-volume formula (see §3) yields vol_{r_M}(M)=detΓ·D_M≥J^−1/2. For r_M>0, AMGM R≥r_M exp(−ln J/r_M)≥r_M−ln J. If r_M=0 then D+k≤0 immediate. Thus
D+k := r1−R+k ≤ ln J = ln|dD_K^{disc}|.
This is stronger than the preliminary exterior-denominator bound 2ln J. Published release39 also includes primitive image/saturation index factors ≥1, which may be retained if useful.

## 2. Nonorthogonal gluing index

The full-rank sublattice Λ_K⊕Λ_{K0} inside Λ_{K1} has index I. For z=kvec+k0 ∈Λ_{K1}, A z=−d kvec integral, hence d kvec∈Λ_K and d k0=d z−d kvec∈Λ_{K0}. Thus H=Λ_{K1}/(Λ_K⊕Λ_{K0}) killed by d; projection of decomposition kvec modulo Λ_K injects H into (1/d)Λ_K/Λ_K, similarly K0. Choose integral bases of Λ_K and Λ_{K0}; let G_K and G_0 be their Gram matrices and B the cross Gram matrix (integer pairings). B has rational rank k=rank T because K0 graph over Z0, pairings with K exactly T map.

For a coset H represented by (u/d,v/d) where u,v coordinate integer vectors in chosen bases, lattice integrality gives G_K u+Bv≡0 mod d. Map H→(Z/d)^s via G_K u mod d; well-defined homomorphism. Its kernel is a subgroup of D_K^{disc}[d] under kvec=u/d modulo Λ_K, since G_K u divisible d iff kvec belongs dual lattice, and d kvec is in Λ_K. Image contained in image B mod d, size≤d^k by Smith rank over Q. Hence I≤|D_K^{disc}[d]| d^k. Symmetric argument with G0 and B^T gives I≤|D_K^{disc}_0[d]| d^k≤D00² d^k, where D_K^{disc}_0=Λ_{K0}^*/Λ_{K0}.

Since K0 is graph T over subspace orthogonal to K, the volume of union of orthonormal bases of K and K0 equals det(I+T^T T)^−1/2 (can choose orthonormal graph basis (T;I)(I+T^T T)^−1/2). Thus
D1² = D0² D00² / [I² det(I+T^T T)]
≥ D0² D00² exp(−||T||²)/I²
≥ D0² exp(−||T||²)/(I d^k)
≥ |dD_K^{disc}| exp(−||T||²) d^(−2k).
Last equality uses |dD_K^{disc}|=D0²/|D_K^{disc}[d]|. Therefore
ln |dD_K^{disc}| ≤ 2ln D1 +2k ln d + ||U0||²/d².
No orthogonality assumption on K and K0; the angle factor explicit.

## 3. Integral skew bilinear form controls cross rank

K1 invariant under A (both K and K0 invariant), so A|K1 maps Λ_{K1} into itself. In orthogonal splitting K⊕Z0 its block is [−dI,U0;0,0]. Skew difference Ω=A|K1−(A|K1)^T therefore rank 2k, squared Frobenius 2||U0||². Its bilinear pairings with lattice vectors integral: <Ω x,y>=<Ax,y>−<x,Ay>∈Z. Consequently Ω maps L=Λ_{K1} into L^* (not necessarily L).

General exact lattice volume formula: for real linear map B with lattice L domain, image lattice B L in im B and rational kernel, vol_rank(B)=det(B L) det(L∩ker B)/det L. Choose lattice basis respecting saturated kernel; orthogonal projected remaining lattice on ker⊥ has covolume det L/det(L∩ker); B restriction multiplies by vol_rank. This requires image lattice discrete, true here since ΩL⊂L^*.

Since Ω skew, im Ω=(ker Ω)^⊥. For any rational W relative to L, det(L^*∩W)=det L^*·det(L∩W⊥), using projection duality on orthogonal complement; can prove by basis extension and determinant factorization. Here det L=D1, so det(L^*∩im Ω)=det(L∩ker Ω)/D1. Because ΩL is sublattice of L^*∩im Ω, previous volume formula gives
vol_{2k}(Ω)≥det(L∩ker Ω)^2/D1² ≥D1^−2.
For k>0, AMGM yields 2||U0||²≥2k D1^(−2/k)≥2k−4ln D1, hence k≤||U0||²+2ln D1. For k=0 immediate. This uses integral pairings, no assumption transpose maps original lattice or ambient projection integral.

## 4. Combined lower on kernel determinant (strong nonlinear tangent)

Write u0=||U0||², L=ln D1/R≥0, p=k/R, δ=b1−1=(r1−R)/R, a_d=2ln d−1>0. Combine strong §1 and gluing §2:
D+k≤lnJ≤2ln D1+2k ln d+u0/d²,
therefore δ ≤ 2L+a_d p+η/d² since u0≤ηR.
Retain exact skew AMGM from §3:
k ln(k/u0)≤2ln D1 for k>0 (u0>0 in that case), hence p ln(p/η)≤2L if η>0. For p=0 use continuous value0; if η=0 then p=0.

For any fixed ρ≥1, c_ρ=1+lnρ>0, convex tangent of p ln(p/η) at p=ηρ gives p ln(p/η)≥c_ρ p−ηρ when η>0. Thus c_ρ p≤2L+ηρ, also true when η=0 because p=0. Substitute into δ bound:
L≥ [δ−η/d²−a_d ηρ/c_ρ]/[2+2a_d/c_ρ].
Take maximum over any finite list of ρ≥1 and zero. All coefficients finite even η=0; no division by η. In particular ρ=1 yields the weaker linear loss [δ−(2ln d−1+1/d²)η]/(4ln d). Larger ratios can substantially strengthen at small η. For d4, the [previous feasible exact q34 witness](Q34-Rational-Relaxation-Witness.md) b1=1.158,η=.0004,τ=.25, max over powers2 ρ=1..512 occurs ρ64, exact V8 outward loss ∈[.055514634,.055514640]. Existing first-unfiltered U1 upper1.522515513 minus lower loss =1.467000879 < req1 lower1.4728375. Thus the previously exhibited relaxation witness is excluded before any entropy charge. This is not full q34 proof.

An exact stronger identity retains det(Λ_{K1}∩kerΩ)≥1 term and primitive saturation index; not needed here. No double counting: the D1 penalty comes from exact torsion-volume identity, prior energy/stack/KL all upper-bound vol(J) and do not include D1.

## 5. How this enters previous transfer

Unfiltered j=1 multiplier J=A^T C A (same C A^j as earlier at j=1). Since im(CA)⊂im A and A^T injective on im A, ker J=ker(CA)=K1. For any integral matrix J rank r, exact identity vol_r(J)=|Tor coker J|·det(Λ_ker J)·det(Λ_ker J^T) follows same volume formula with ambient Z^n domain and primitive saturation of image, and equality detΛ_image=detΛ_leftkernel (unimodular ambient orthogonal complement). Thus |Tor coker J|≤vol_r(J)/D1. Prior torsion subgroup lower unaffected. Every prior normalized first-unfiltered upper U1 may subtract new nonnegative penalty lower c_D(b1,η). In particular entropy deficit δ1=U1−req1 can be replaced by U1−c_D−req1, then test same joint allocation and nil entropy constraints; penalty independent of volume factor upper. This same fixed lattice factor remains when unfiltered top-energy, nil entropy and sharper stack bounds replace raw volume; all previous derivations of reductions still apply, subtract lattice penalty once. It does NOT automatically apply to filtered j1, whose kernel includes extra eigenvalue-one space, or to j2. Those need separate proof. No threshold claim.

## 6. Auxiliary quotient volume identity (possible next step)

L=P_V Z^n=Λ_V^*, det L=1/D0. For j≥1, W_j=im X^j, let K_j=K⊕ker X^j, D_j=det Λ_{K_j}, E_j=det(V∩ker (X^j)^T∩Z^n). X induced integral endomorphism on L because A preserves K. det(L∩ker X^j)=D_j/D0 by projection of saturated kernel lattice along K; and det(L∩W_j)=det L·det(L^*∩W_j⊥)=E_j/D0. Exact lattice volume formula gives vol(X^j)=[L∩W_j:X^j L]·D_j E_j/D0≥D_j E_j/D0. Thus for j1, ln D0−ln D1−ln E1≥(r1/2)ln(r1/(R−||U||²))≥(r1−R+||U||²)/2. This is another quantitative constraint but D0 itself unbounded, so not directly substituted without additional gluing bridge. The main D1 penalty above is usable independent of it.

Independent audits establish the lattice, volume, and tangent inequalities. The point diagnostic below is reproducible; no full parameter coverage or new Lean theorem is claimed.

## 7. Refined log-AMGM tangent and exact interval patch
Retain exact AMGM in §1: ln J ≥ r_M ln(r_M/R) (and +2ln primitive image/index if desired), rather than its linear tangent at R. Normalize r_M/R=b1+p. Convex tangent of x ln x at b1>0 gives (b1+p)ln(b1+p) ≥ b1 ln b1+(1+ln b1)p. Combining with gluing gives
b1 ln b1≤2L+a(b1)p+η/d²,
a(b1)=2ln d−1−ln b1.
On generic d4 checker domain b1≤3, a(b1)>0. Use same fixed-ratio entropy tangent p≤(2L+ηρ)/(1+lnρ) and obtain stronger
L≥[b1 ln b1−η/d²−a(b1)ηρ/(1+lnρ)]/[2+2a(b1)/(1+lnρ)].
Take max zero and ρ powers2 from1 to512. Exact patch /agent_notes/yeo-q34-kernel-discriminant-loss-patch.js defines this outward interval lower; insert before test(), subtract only from raw U1 in test. It returns zero if coefficient a lower nonpositive (safe fallback beyond intended domain). All division denominators strictly positive. For eta=0 still safe as p=0; no eta logarithm. This supersedes linear version §4 for application.
Important integration check: actually modify the U1 assignment in test(), not explanatory comment containing same substring. One preliminary diagnostic accidentally replaced comment and so did not include lattice loss; discarded. Actual code insertion verified and exact witness direct prune expected. Do not run huge full-domain without independent review and useful diagnostic; root independently found some relaxed points still feasible.

## 7. Retaining the exact AMGM rank term

The exact rank bridge also gives R≥r_M exp(−ln J/r_M), so ln J/R≥(b1+p) ln(b1+p) for positive r_M. For b1≥1, the convex tangent of x ln x at b1 gives

    ln J/R ≥ b1 ln b1 + (1+ln b1)p.

Combine this with the gluing inequality in §2. With a=2 ln d−1−ln b1, if a≥0, obtain

    L ≥ [b1 ln b1−η/d²−a ηρ/(1+lnρ)]/[2+2a/(1+lnρ)].

If a<0, dropping the nonpositive term a p instead gives L≥(b1 ln b1−η/d²)/2. On the standard d4 compact domain b1≤3, a>0. As before take the maximum with zero and the earlier lower bounds. In the interval checker, if b1_lo≥1 and the lower endpoint of a is nonnegative, interval multiplication, division by positive denominators and outward endpoints give a valid lower bound. Otherwise the earlier bound remains valid. Subtract the loss only once from the first unfiltered upper U1, before all dependent entropy and linear resource tests. The filtered and second-power direct upper bounds are unchanged.

[Standalone exact point diagnostic](evidence/q34-discriminant-penalty-diagnostic.js) uses the earlier outward 10^9 arithmetic and q34 correlated FM predicate, with both new penalty formulas and ρ=2^i, i=0,…,9. [Native receipt](evidence/q34-discriminant-penalty-diagnostic.json): the old rational point now has U1 upper 1.522515513, penalty lower 0.061505212, corrected upper 1.461010301, below the rigorous requirement lower 1.472837500 (prune reason 1). Another diagnostic point is pruned by the existing LP after the new loss; three listed rational parameter points are still **unexcluded** by this predicate. These remaining points are merely relaxation inputs, not proven feasibility of all matrix constraints or actual matrices. The point diagnostic deliberately does not run a whole-domain search. Source SHA-256 `8d3b559dc0d8121b1ce0e9feefa716fdd4db74639461f5d32d80c1c2e98b5ee6`. No unrestricted q34 proof.
