# A minimal counterexample to the rank budget and a one-credit torsion theorem

Research note for Cycle 19; written arguments, not an end-to-end formalization or a priority claim. Use the notation of [Schur Surplus](Schur-Surplus.md): A integral, d≥2, C=dI+A, K=ker C, K′=ker Cᵀ, s=dim K, R=||A||_F²−sd², m=rank A−s, k₁=dim ker A, ν the zero algebraic multiplicity, T the order of torsion of coker C. All vector spaces and ranks without a subscript are real. Distinguish the sufficient rank budget R≥m from the first-nullity torsion target T≤d^{k₁}(d+1)^R.

## 1. The rank budget fails, sharply in dimension

Set v=(1,1,5,11)ᵀ, L=vᵀv=148 and

```
A₀ = [ 0, 0,  0, -1]
     [ 0, 0,  0, -1]
     [-1, 0, -2, -4]
     [-1,-1, -4, -9].
```

For every integer t≥0 put d=11+148t and A=A₀−t vvᵀ. Then s=1, k₁=1, ν=3, R=1, m=2, and T=1. Therefore the rank budget is false; **the torsion bound is not contradicted**. Orthogonal direct sums of b copies at the same shift give deficit m−R=b and retain T=1.

Proof. Direct expansion gives χ_{A₀}(x)=x³(x+11) and A₀v=−11v. The rank-one update acts trivially on the quotient by Qv, so χ_A(x)=x³(x+d), Av=−dv. Hence s=1. The first two rows of A coincide, and entries (4,1) and (3,1) of its adjugate (1-based) are t and −13t−1 respectively. These complementary signed third minors are coprime, so rank A=3 over Q and over **every** prime field; in particular k₁=1. Squaring gives ||A||_F²=122+2·11·148t+148²t²=d²+1. For C the coefficient of x in det(xI+C)=x(x+d)³ is d³, a sum of principal third minors. Therefore T divides d³. At every prime ℓ dividing d, C≡A mod ℓ has rank 3, so ℓ does not divide T. This proves T=1 without extrapolating a finite sweep. For t=0 the first row of adj(C) is (13,9,44,99), providing a quick independent check.

Minimality. At s=0 an integral matrix has rank at most squared Frobenius norm. At s≥1 and n≤3, if m≤1 the only obstruction would be R=0<m; but R=0 implies A=−dP_K by orthogonal splitting, hence m=0. If m≥2 then n=3, s=1 and A invertible. Remove the s copies of x+d from χ_A; the remaining two eigenvalues have nonzero integral product, so their squared moduli sum to at least two. Schur triangularization gives R≥2. This proves minimality in dimension (not minimality in shift d).

## 2. The first missing credit is harmless for pure spectrum and prime shift

**Theorem.** Suppose d is prime, χ_A(x)=x^ν(x+d)^s, and s=dim ker C. If m≤R+1, then T≤d^{k₁}(d+1)^R. This permits one actual rank-budget failure, does not assume either kernel is coordinate, and does not assume a priori bounds on their covolumes. No general claim for arbitrary spectra, composite d, or larger deficits follows.

Proof. Here ν=n−s=k₁+m. The old result handles m≤R, so assume m=R+1. Let u,u′ be exterior products of primitive bases of the lattices in K,K′, h=|⟨u,u′⟩|, J=||u||·||u′||. The zero eigenvalue of C is semisimple by the specified characteristic polynomial and geometric multiplicity. The rank-(n−s) compound of C is ±T times the outer product of the primitive orthocomplements of u′ and u. Taking the trace (sum of principal minors) gives Th=d^ν by the coefficient of x^s in det(xI+C). In particular h is a positive divisor of d^ν. If h>1 then primality gives h≥d and T≤d^{ν−1}=d^{k₁+R}, as required.

If h=1, let P denote orthogonal projection onto K and W=A+dP, so ||W||_F²=R. For x∈K′, Wᵀx=−d(I−P)x. For principal angles θ_i of K and K′, summing the squared norms of this identity on an orthonormal basis of K′ yields Σ_i sin²θ_i≤R/d². The Gram determinant identity yields h²=J²∏ cos²θ_i≥J²(1−Σ sin²θ_i)≥J²(1−R/d²). If R<d²/2 this forces J²<2; J² is a positive integer (sum-of-squares norms of primitive integral blades), so both heights equal one and both kernels are coordinate. For coordinate K the remaining columns of A are integer, their squared norms sum to R, and they provide at most R additional independent directions. Thus m≤R, a contradiction. If R≥d²/2, R is integer ≥2 and the first three binomial terms give (1+1/d)^R≥1+R/d+R(R−1)/(2d²)≥3/4+d/2+d²/8>d. Therefore d^ν=d^{k₁+R}d<d^{k₁}(d+1)^R. This closes both cases. For m=R+1 equality is impossible: in the h>1 case m=R+1 implies R>0 by the zero-energy case; in the other case the binomial inequality is strict. For m≤R the old equality classification applies.

## 3. Safe orthogonal localization, not an integral change of orthonormal basis

When K=K′, the integral Gram matrix G=AᵀA satisfies Gv=d²v on all K. Delete s factors x−d² and all k₁ factors x from the monic integral characteristic polynomial of G. The m remaining roots are positive with integral product ≥1, so their sum R≥m by AM–GM. Furthermore the product of the positive singular values of C is T H(K)². The remaining domain K^⊥ decomposes into k₁ zero singular directions of A and m positive ones, with singular values σ_i, Σ σ_i²=R. Hadamard yields the stronger explicit bound
  T H(K)² ≤ d^{k₁} ∏_i(d+σ_i) ≤ d^{k₁}(d+√(R/m))^m
with the final factor 1 at m=0. Equality in the first-nullity coarse bound retains the prior coordinate-diagonal classification; a non-coordinate height is not discarded in this sharper estimate.

More generally take ANY orthogonal decomposition over Q into rational subspaces V_i invariant under both A and Aᵀ. Each A_i and G_i=(AᵀA)|V_i preserve the lattice V_i∩Zⁿ. Thus their characteristic polynomials and tr(G_i)=||A_i||²_F are integral, although an orthonormal basis of V_i need not be integral. Define s_i, m_i, R_i, k_{1,i}, ν_i locally. On components with s_i=0 the positive roots of χ_{G_i} have integral product ≥1, giving R_i≥m_i even with arbitrary zero Jordan defects. On an active component s_i>0, remove (x+d)^{s_i} and x^{ν_i} from χ_{A_i}; the remaining k_i=dim V_i−s_i−ν_i nonzero roots have integral product of absolute value ≥1. Schur beginning with ker(A_i+dI) gives integer R_i−k_i≥0. Equality forces zero columns in the zero group and equality in all diagonal-column energy comparisons, so A_i is unitarily diagonal in that Schur basis and δ_i=ν_i−k_{1,i}=0. Hence if δ_i≤1 then R_i≥k_i+δ_i=m_i. Alternatively, whenever the shifted kernel reduces A_i, the previous Gram-factor proof applies directly on that component. If each active block passes either test then summing gives R≥m, irrespective of total zero Jordan defect or coordinate supports. This argument does NOT multiply torsion across a decomposition into rational subspaces where the integer lattice need not split. An entirely algebraic computable subspace containing K is obtained by repeatedly closing its rational span under A and Aᵀ until its dimension stabilizes; the complementary rational reducing subspace is inactive.


## 4. Stronger prime-power theorem: the integral oblique projector

In §2 replace “d is prime” by “d is a prime power”. More generally the same conclusion holds for any d if h≥d or h divides d. In this proof the angle argument in §2 can be replaced entirely, not added as a separate hypothesis.

Let Q be the projection onto K along im C, well-defined by semisimplicity. With integer primitive lattice bases V,V′ of K,K′, Q=V(V′ᵀV)^{-1}V′ᵀ since its image is K and its kernel (K′)^⊥=im C. Thus hQ is integral, h=|det(V′ᵀV)|. If d=p^a and h<d, the exact identity Th=d^ν implies h=p^b, b<a, hence h|d. It is therefore enough to consider h≥d (already sufficient by Th=d^ν when m≤R+1), and h|d. In the latter case M=A+dQ is integral. In the orthogonal splitting K⊕K^⊥, write A=[−dI,U;0,X]. The quotient X is nilpotent since χ_A(t)=t^ν(t+d)^s. The image of C is the graph of U(dI+X)^{-1}. Thus Q=[I,−U(dI+X)^{-1};0,0] and M has zero columns on K and remaining block column [U X(dI+X)^{-1}; X]. Since X commutes with dI+X and its inverse, the kernel of this block column is exactly ker X, so rank M=rank X=m. Also R=||U||²_F+||X||²_F.

If R≤d²/2, nilpotence gives tr(X²)=0, whence ||(X+Xᵀ)/2||²_F=||X||²_F/2. Consequently dI+X+Xᵀ is positive semidefinite, by ||(X+Xᵀ)/2||_op≤√(R/2)≤d/2. Expanding squared norms gives ||Xz||²≤||(dI+X)z||² for all z, so ||X(dI+X)^{-1}||_op≤1. Apply the Frobenius–operator product bound to the upper block of M: m=rank M≤||M||²_F≤||U||²_F+||X||²_F=R. Here the rank/energy integrality step for M is in the original standard integer basis; the orthogonal splitting was only used to evaluate invariant rank and norm. This conclusion does not even assume m≤R+1: whenever h divides d and R≤d²/2 in the pure-spectrum class, the full rank budget holds.

If R≥d²/2 and m≤R+1, use the binomial estimate at the end of §2; h≥1 suffices. This proves the prime-power result. For m=R+1 the torsion inequality remains strict, and equality in the older m≤R class is unchanged. The hypotheses “h divides d” and “h divides d^ν” are different for general composite d; do NOT silently replace the former with the latter. The unrestricted all-shift torsion conjecture remains open.

## 5. Unconditional first-nullity theorem in dimensions at most four, ALL integer shifts

The dimension-4 counterexample refutes only the rank budget: for every n≤4 and every integer d≥2 the original first-nullity torsion bound and coordinate-diagonal equality classification hold. Indeed if s=0, if A is invertible, if m≤1, or if n−s≤2, the already proved rank budget applies (invertible: remove shifted factors from χ_A and apply AM–GM to all remaining nonzero eigenvalue squared moduli). The sole remaining possibility with m>R is n=4, s=1, rank A=3, m=2, R=1 (R=0 gives m=0). Here k₁=1, k=3−ν; Δ=R−k=ν−2 is nonnegative, and if ν=2 then Δ=0 would imply ν=k₁, impossible. Thus ν=3, hence the pure-spectrum identity Th=d³ holds, independently of d's factorization. K=K′ would imply R≥m by §3, so the primitive Plücker blades of K and K′ are not proportional. Consequently D=J²−h² is a positive integer. The angle bound of §2 implies D d²≤R J²=R(D+h²). At R=1, this gives h²≥(d²−1)D≥d²−1, so integer h≥d. Therefore T≤d²<d(d+1)=d^{k₁}(d+1)^R. Equality is impossible in this exceptional case and has the previous coordinate-diagonal classification everywhere else. In particular a counterexample to the genuine torsion bound would have to have dimension at least five. This dimension-4 result and the all-dimension prime-power result in §4 complement one another.


[Cycle19RankBudget](../../lean/Cycle19RankBudget.lean) checks finite integer norm, kernel and minor certificates for d=11. [Exact family checker](check_rank_budget.py) verifies 131 sampled parameters with exact minors and characteristic-polynomial evaluations. Matrix-rank conclusions, the infinite parameter family and general positive theorems are written proofs.

