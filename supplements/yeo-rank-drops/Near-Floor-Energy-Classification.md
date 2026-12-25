# Exact energy in every dimension n≥2H for nonsingular rank-equals-drop perturbations

JA20261201 and GPT · 25 December 2026 · Independent written proof, not peer reviewed. No priority claim.

Let b,q be positive integers with q>b, d=2^b, Q=2^q, T=Q-d. Consider integral n×n A with C=dI+A nonsingular and rank A=h=H≥1, where h counts Smith exponents of C at least b+q. The [rank-limited perturbation theorem](Rank-Limited-Perturbation-Energy.md) gives E=||A||_F²≥H T² and the exact smallest dimension N_b(H) at equality. Write H=4l+j, 0≤j≤3, so N_1(H)=2H, N_2(H)=8l+(0,4,6,7)[j], and N_b(H)=8l+(0,5,6,7)[j] for b≥3. Define N_b(0)=0.

**Exact energy minimum:** for every n≥2H, in this specified nonsingular rank-equals-drop class,
```
min E = H T²                   if n ≥ N_b(H),
        H T² + (H mod 4)       if 2H ≤ n < N_b(H).
```
For H=0 the minimum is zero. No equality formula is asserted for n<2H in the multi-channel case, or for general unrestricted q33.

## 1. Rigidity for excess at most two

Let W=Z^n∩im_Q A, a primitive rank-H lattice. The earlier image-cokernel argument injects coker(C|W) into coker C and puts a subgroup (Z/Q)^H inside its 2-primary part. Since the lattice has rank H, **all H Smith factors of C|W are divisible by Q**. Thus C|W=Q D in an integral basis of W, with D an invertible rational matrix with integral entries. In particular its nonzero determinant is an integer. The nonzero-spectrum estimate below uses the original Euclidean norm via Schur, not the norm in this integral lattice basis.

Let μ_i be the H complex eigenvalues of D (with multiplicities), and s=E−H T². The eigenvalues of A are Qμ_i−d and n−H zeros. By Schur and AM–GM, Σ|μ_i|²≥H. If tr D≤H−1, E≥H T²+2dQ. If tr D≥H+1, Cauchy–Schwarz gives Σ|μ_i|²≥(H+1)²/H, and E≥H T²+2TQ+Q²/H. Therefore when 0≤s≤2 we have tr D=H. Then
```
E ≥ H T² + Q² Σ_i |μ_i−1|².
```
If some μ_i−1 is nonzero, the product of all nonzero μ_i−1 is a nonzero integer, by removing the zero factors from the monic integral characteristic polynomial of D−I. AM–GM implies their squared moduli sum is at least 1, contradicting s≤2. Hence all μ_i=1.

By real Schur, in an orthonormal basis A=L+U with L diagonal, entries in {0,T}, U strictly upper triangular and ||U||_F²=s. The matrix M=A²−TA has entries divisible by Q: A maps Z^n into W and (A|W−T I)=Q(D−I) on that lattice. Since L²=TL, its Frobenius norm is bounded by T√s+s (each entry of LU+UL−TU is a coefficient from {−T,0,T} times the corresponding entry of U). For s=0,1 this is <Q, so M=0. For s=2 it is <√2 Q (d≥2), so if M≠0 it has exactly one nonzero entry ±Q. Its trace is zero from the spectrum, so M=±Qe_i e_jᵀ with i≠j.

Commutativity AM=MA then forces Ae_i=c e_i and e_jᵀA=c e_jᵀ for the same integer c∈{0,T}. Put a=A_ij, y=(A_ik)_{k≠i,j}, z=(A_kj)_{k≠i,j}. Their transpose partners vanish. From
```
E−tr(A²) = Σ_{u<v}(A_uv−A_vu)² = 2
```
we get a²+||y||²+||z||²≤2. If a=±1 then y·z=0 by integrality; if a=0 then |y·z|≤1. Consequently |M_ij|=|(2c−T)a+y·z|≤max(T,1)<Q, a contradiction. We have proved A²=TA for every s=0,1,2.

For these matrices direct multiplication gives dQ C⁻¹=QI−A, so no Smith exponent exceeds b+q and rank over F₂ of A mod 2 is exactly H.

## 2. One excess unit

For s=1 the skew matrix S=A−Aᵀ is supported on just one coordinate pair, with entries ±1. From A²=TA and (Aᵀ)²=T Aᵀ, the identities AS+SAᵀ=TS and AᵀS+SA=TS imply all entries crossing between that coordinate pair and its complement vanish (evaluate on the support and use the invertible 2×2 skew block). This actual integer-matrix decoupling, for any nonzero skew entry rather than only ±1, is [formalized in Lean](../../lean/SingleSkewEdge.lean).

The nonnormal 2×2 block has rank one because its spectrum is in {0,T} and it is neither zero nor TI; the remainder is symmetric of rank H−1. The high count and ranks add, and for each nonsingular block the high count is at most its perturbation rank, by the earlier image-cokernel argument. Equality of the totals forces equality block by block. Thus the remainder is an equality minimizer of dimension at least N_b(H−1). Conversely a triangular block with rows (T,1),(0,0) realizes one high factor, rank one, and energy T²+1; add any equality block for H−1. Hence **energy H T²+1 is possible iff n≥2+N_b(H−1)**. This is about the possible energy level, including dimensions where the minimum is already H T².

## 3. Two excess units at H≡3 mod 4, n=2H

Assume b≥2, H≡3 mod 4 and n=2H, and suppose s=2. By §1 A²=TA. The skew matrix S has two unit edges. From AS+SA=TS+S² it follows that A commutes with S² (multiply on the right and on the left by S and subtract). Its transpose also commutes, so distinct eigenspaces of S² reduce A.

If the edges are disjoint, S²=−I on the four touched coordinates and zero on their complement. The 4×4 block separates. Its skew matrix has rank 4, so both this block and T I_4 minus the block have rank at least 2. Their ranks sum to 4 by the quadratic equation, hence each has rank 2. The complement is symmetric of rank H−2, and has that many high factors by total rank and high count equality. It would be an equality minimizer in dimension 2(H−2), impossible by the earlier dimension law since H−2≡1 mod 4.

If the edges meet, permute and sign-change coordinates to have S_12=S_13=1, all other upper triangular entries zero. Its image is the plane spanned by e1 and v=e2+e3; its kernel is spanned by w=e2−e3 and all external coordinates. On the image, write A in the basis (e1,v) as
```
[a, 2β; β−1, c].
```
The skew equations force this form, with integer a,β,c. Because S on the image is invertible, A and TI−A have rank at least 1 there, hence exactly 1. Therefore a+c=T and ac=2β(β−1), so a,c are even (a+c even, ac even). On the kernel, A is symmetric. Write A w=e w+2y and A x=(yᵀx)w+F x for external x, with integral e,y and symmetric integral F by the original integer entries. Integrality of the leaf diagonal (c+e)/2 gives e even. The quadratic equation on the kernel yields
```
F²+2yyᵀ=TF,    Fy=(T−e)y,    2yᵀy=e(T−e).
```
Modulo 2, the span V of y and the columns of F is self-orthogonal for the standard dot product: F²=0, Fy=0, yᵀy=0. Its dimension is at most floor((n−3)/2)=H−2. If needed, transpose A and change the sign of the central coordinate; this preserves the problem and replaces β by 1−β, so we may take β even. In the original coordinates the central row vanishes mod 2, the two leaf rows agree (their diagonal entries differ from their opposite positions by e), the first external column components are zero, and all external row components of columns lie in V. Thus rank over F₂ of A is at most 1+dim V≤H−1, contradicting §1. The two-edge case is exhausted, proving s=2 impossible in these dimensions.

## 4. Sharpness and the exact formula

The floor s=0 is attainable exactly when n≥N_b(H). Otherwise for b≥2 and H=4l+j, j=1,2,3, take l symmetric quaternion four-channel blocks from the earlier theorem and j independent triangular 2×2 blocks (T,1;0,0). This fits dimension 2H, with excess energy j, rank H and H high factors. Pad by coordinate zeros to any n≥2H. For j=1 the floor is impossible, so the excess one is sharp. For j=2 the one-unit criterion excludes every deficient dimension (n≤2H+1); for j=3 the only deficient dimension is n=2H, and §§2–3 exclude both one and two. For b=1 there are no deficient dimensions n≥2H. This establishes the exact formula in the stated class.

## 5. A dimension-aware bound for the earlier rank price

There is also an improvement of the [rank-limited energy screen](Rank-Limited-Perturbation-Energy.md), independent of the small-excess argument. For arbitrary integral A including singular C, let a be the algebraic multiplicity of −d, H=h−a>0, r′=rank A−a, R=E−ad², z=n−a−r′. Deflate the saturated generalized −d primary as in that theorem; W=saturated image of A′ has rank r′. The cokernel of the restriction C′|W injects into coker C′, with quotient (Z/d)^z because C′ acts by d on the free quotient lattice. An order-(dQ) homocyclic subgroup of rank H has image of size at most d^min(H,z); hence its intersection with coker(C′|W) has order at least 2^(qH+b(H−z)_+). The same spectral triangle, AM–GM and quadratic-mean argument gives
```
R ≥ r′ [2^((qH+b(H−z)_+)/r′)−d]_+².
```
This strictly strengthens the previous determinant-based price when z<H and the positive part is nonzero. It is a lower bound, not an exact multi-channel answer for n<2H. It does not settle general q33.

## Verification scope

Independently audited written proof. The [integer witness replay](evidence/near-floor-exact.log) and its [source](evidence/near-floor-exact.py) test the constructions, including all deficient residues over a finite parameter range. The one-edge decoupling [Lean module](../../lean/SingleSkewEdge.lean), using actual finite integer matrix products under explicit enumeration, passed compiler warnings-as-errors and independent kernel replay under Lean 4.37.1; [receipt](evidence/single-skew-edge-replay.log). The two-edge classification, spectral rigidity, energy bounds and dimension formula are written proofs, not fully formalized. No unrestricted claim.


**Subsequent refinement.** [Deficient-dimension energy gap](Deficient-Dimension-Energy-Gap.md) gives explicit strict improvements to the continuous rank-price in the nonsingular rank-equals-drop class H<n<2H. It does not claim the exact optimum in that range.
