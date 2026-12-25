# Exact Gram Schur complement rank-continuity resource

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary mathematical result, independently audited. This strengthens the earlier Mirsky near-reducing estimate and the simpler rank-U theorem, but does not close unrestricted q34.

Let integral A, d=2^b≥2, C=dI+A, K=ker C, s=dim K. In Euclidean K⊕V coordinates, A=[−dI,U;0,X], R=||U||²+||X||²>0, η=||U||²/R, b1=rank X/R. Put k=rank U, F=ker U⊂V, E=F⊥, X_F=X|F, X_E=X|E. Let F0=ker(X_FᵀX_F−d²I_F), z=dim F0. Then the exact multiplicity of d² in Gram AᵀA is s−k+z. Define m=(k−z)_+, t=m/R. In particular if z≥k then r1≤R−(d²−1)(z−k), in particular b1≤1.

For m>0, the following two extra resources hold:
```math
 b_1-1\le c_d t,\qquad c_d=1.266\ln d+.085\ln2,
```
```math
 t\ln(t/\eta)\le 2b_1\ln d+\frac{1}{d^2}-2z/R. \tag{1}
```
At d4, c_d=2.617 ln2<1.814. The second inequality implies rank continuity O(1/ln(1/η)) as η→0 with better constants than the old matching/Mirsky proof, and the first eliminates its sqrt-error term. No matrix-dimensional bound or semisimplicity of −d is required. The rank-U consequence b1−1≤c_d k/R follows immediately, so k≤5R/907 suffices b1≤1.01 (1.814=907/500). The broader stronger condition m≤5R/907 suffices as well, admitting cancellation from exact Gram eigenvalues.

## 1. Exact multiplicity and pseudo-determinant

For k>0 restrict Gram−d²I to K'=(ker Uᵀ)⊥⊂K of dimension k and V; K' complement in K contributes exactly s−k zero eigenvalues. The U block U_E:E→K' is invertible. In K'⊕E⊕F coordinates the restricted symmetric matrix is

D=[0,−dU_E,0; −dU_Eᵀ,B_EE,B_EF; 0,B_FE,B_F],

with B_EE=X_EᵀX_E+U_EᵀU_E−d²I_E, B_EF=X_EᵀX_F, and B_F=X_FᵀX_F−d²I_F. A kernel vector has E component zero, F component f∈F0, K' component T f=(dU_Eᵀ)^{-1}B_EF f. Thus ker D is exactly the graph of T:F0→K', proving the stated multiplicity. For k=0 the formula directly follows from block diagonal Gram.

For the exact product of nonzero eigenvalues, write D=[H,C0; C0ᵀ,B_F], where H=[0,−dU_E;−dU_Eᵀ,B_EE] is invertible and C0=[0;B_EF]. Then det H=(-1)^k d^{2k}det(U_EᵀU_E), H^{-1}C0=[-T_all;0] for T_all=(dU_Eᵀ)^{-1}B_EF. In particular C0ᵀH^{-1}C0=0. For real ε near zero,
det(D+εI)=det(H+εI) det(B_F+εI−C0ᵀ(H+εI)^{-1}C0).
The second factor has first derivative perturbation I+C0ᵀH^{-2}C0. In orthogonal F0⊕F0⊥ coordinates, the leading ε^z coefficient is det(I+TᵀT) det' B_F, by expansion or a second Schur complement on the invertible F0⊥ block. The first factor has constant det H. Thus
|det' D|=d^{2k}det(U_EᵀU_E) det(I+TᵀT) |det' B_F|.
Sylvester determinant identity gives equivalently
|det' D|=det(d² U_EᵀU_E+B_E0 B_E0ᵀ)|det' B_F|,
where B_E0=X_Eᵀ X|F0. This is valid for z=0 by empty products, and for all zero B_F by the same leading coefficient argument.

On F0 the map X|F0/d is an isometry, so B_E0 B_E0ᵀ=d² X_Eᵀ P_H X_E where H=X(F0), orthogonal projection P_H. Let Q=U_EᵀU_E+X_EᵀP_H X_E. This positive definite k×k matrix is a rank-at-most-z PSD update of U_EᵀU_E. When m=k−z>0, its smallest m eigenvalues sum ≤||U_E||²=ηR, by the rank-z eigenvalue interlacing principle (minmax, or restrict to kernel of PSD update of dimension at least m). Its largest z eigenvalues sum ≤tr Q≤||U_E||²+||X_E||²≤R−d² z, since F0 contributes exactly d² z to ||X_F||². AMGM yields
det Q≤(ηR/m)^m ((R−d²z)/z)^z,
where the second factor is interpreted as 1 for z=0. For z>0 in the m>0 case, R−d²z≥||U_E||²>0.

## 2. Integer resultant and normalized bound

The original Gram characteristic polynomial is monic integral. Strip every factor t and (t−d²), giving polynomial P with P(d²) a nonzero integer. Its value in absolute magnitude equals |det' D|/d^{2(n−rank A)}, since zero eigenvalues of Gram give eigenvalue −d² of Gram−d²I and Gram−d²I's other removed zero factors were already omitted from det'. Here rank A=s+rank X, hence n−rank A=dim V−rank X. For every nonnegative λ≠d², |λ−d²|≤d² exp(λ/d²). Therefore
|det' B_F|≤ d^{2(dim F−z)} exp(||X_F||²/d²−z),
where the subtracted z removes the contribution d² z of omitted exact roots. Substitute the determinant cap from §1 and dim F=dim V−k. All dimension powers cancel, proving
1≤|P(d²)|≤d^{2(rank X−z)} (ηR/m)^m ((R−d²z)/z)^z exp(||X_F||²/d²−z).
Taking log and using ||X_F||²≤R, write a=d²z/R∈[0,1). The z term combined with −2z ln d is (R/d²)a ln((1−a)/a), at a=0 continuous value zero. More sharply, retain L as the sum of the largest z eigenvalues of Q (L=0 when z=0). Their AMGM factor is (L/z)^z. Since L≤tr Q≤ηR+||X_E||², we have ||X_F||²−d²z≤R−d²z−L. For z>0, z ln(L/(d²z))≤L/d²−z by ln u≤u−1. Adding (R−d²z−L)/d² gives R/d²−2z; the same result for z=0 follows directly. Thus m ln(m/(ηR))≤2r1 ln d+R/d²−2z, yielding (1). If any factor absent use the stated empty products; η>0 whenever m>0.

## 3. Exact rank surplus and endpoint scope

By minmax on K, at least s positive Gram eigenvalues are ≥d², since ||A k||=d||k|| for k∈K. Strip the exact d² roots (multiplicity s−k+z). If that multiplicity ≥s, removing all s−k+z such roots leaves a monic integral polynomial with positive roots and trace-minus-degree residual R−r1−(d²−1)(z−k)≥0 by integer product at zero and AMGM. This proves the stronger endpoint r1≤R−(d²−1)(z−k). If multiplicity <s, remove exactly s−m roots. The remaining positive-root monic integer factor has trace-minus-degree (d²−1)m+R−r1; at least m of its roots are ≥d². Apply the independently audited three-log scalar inequality in [Three-Log-Gram-Resource.md](Three-Log-Gram-Resource.md) to those roots; its proof only needs positive roots of monic integral polynomial, not their realizing a Gram matrix. Strip t−1 factors before resultants 0,1,1/2. All other scalar contributions are nonnegative. Each of the m large roots costs at least d²−1−c_d, proving r1−R≤c_d m. This is stronger than the root's direct rank-U bound whenever z>0.

For explicit uniform continuity b1≤B and 0<η<1, if t≥sqrtη then ln(t/η)≥.5 ln(1/η), so t≤2[2B ln d+1/d²]/ln(1/η); otherwise t<sqrtη. Hence b1≤1+c_d max(sqrtη,2[2B ln d+1/d²]/ln(1/η)). At η=0 k=0 and b1≤1. Combining with the already proved q34 b1≤1.01 class gives another sufficient condition for d4 high-precision saturation (q34+) via m≤5R/907. As a transparent sufficient condition when d=4, let e_skew be the number of unordered coordinate pairs with A_ij≠A_ji. The integer skew matrix A−Aᵀ is a sum of e_skew rank-two coordinate matrices, and its K⊕V block has rank at least 2k (the K image from V has dimension k, and the V image from K has dimension k). Thus m≤k≤e_skew and e_skew≤5R/907 also suffices. This imposes no denominator-index or semisimplicity restriction.

No unrestricted q34 claim. At previously surviving η≈.05 this resultant inequality alone is weak, but it is an exact integer constraint independent of the common lattice/angle resources. Its advantage is eliminating dependence on unknown s and total matrix dimension, and the cancellation z subtracts exact recovered Gram roots.

## 4. Arithmetic divisibility refinement and split-U resource

The nonzero Smith entries of A have 2-adic valuations v_1≤⋯≤v_r, r=rank A. Put u=s−k+z, actual Gram d² multiplicity. The coefficients of Q_A(t)=char_{AᵀA}(t)/t^{n−r} are, up to sign, sums of squares of (r−i)-minors of A for the coefficient of t^i, by Cauchy–Binet. Since every such minor is divisible by 2^{Σ_{j≤r−i}v_j}, each coefficient is divisible by 2^{2Σ_{j≤r−i}v_j}. The polynomial P(t)=Q_A(t)/(t−d²)^u from §2 satisfies P(d²)=[ε^u]Q_A(d²+ε). Each contributing i≥u term has valuation at least 2Σ_{j≤r−i}v_j+2b(i−u)≥2Σ_j min(v_j,b)−2bu (binomial factors are integers). Hence
ν₂(P(d²)) ≥ 2 max(0,Σ_j min(v_j,b)−bu).
Thus this quantity multiplied by ln2 may be subtracted from the right side of the unnormalized inequality (1). If C has h Smith entries of valuation at least b+q (counting zero entries), then A≡C mod 2^b gives at least h entries of valuation ≥b counting zero Smith entries of A (use equality of rank modulo 2^b by Smith, or equality of reductions and kernel quotient ranks). Therefore Σ_j min(v_j,b)≥b max(0,h−(n−r)). In particular P(d²) is divisible by 2^{2b max(0,h−(n−r)−u)}. This strengthens (1) when n−r+u<h. No claim it always applies nontrivially: nullity of A can be large in the nil-primary regime.

For an independent split-U refinement, set Z0=ker X, U0=U|Z0, U1=U|Z0⊥, p0=rank U0/R, η0=||U0||²/R, η1=η−η0. With m>0 let a=min(m,p0R), ℓ=m−a. The positive eigenvalues of U_EᵀU_E equal those of UUᵀ=U0U0ᵀ+U1U1ᵀ. By minmax rank-p0R interlacing, the sum outside its largest p0R eigenvalues is at most ||U1||²=η1R. In §1 the smallest m eigenvalues of Q are individually at most the largest m eigenvalues of UUᵀ in decreasing order (rank-z PSD update, λ_{z+i}(Q)≤λ_i(UUᵀ)). Hence their first a product factors have squared-eigenvalue sum≤ηR, last ℓ factors have sum≤η1R. AMGM split gives (ηR/a)^a (η1R/ℓ)^ℓ in place of (ηR/m)^m, with empty-factor conventions. One may take min of both caps. When ℓ>0 necessarily η1>0. More strongly the two group sums have total≤ηR and second≤η1R, so one may optimize over that total allocation by the two-bin water filling formula (but the simple split already suffices).

Consequently for a'=a/R and ℓ'=ℓ/R, the left side of (1) may alternatively be replaced by
a' ln(a'/η)+ℓ' ln(ℓ'/η1).
This uses the actual shared η0 from the skew/discriminant and projection-angle resources (not a new independent energy quantity), and gives an exact logarithmic restriction on rank deficit beyond p0 when η1→0. It should be maximized with the original left side, not added. Scope remains weaker than a generic q34 proof, particularly if m≤p0R.


## 5. Retaining the Gram product charge

Use all u=s−k+z exact d² factors in the stripped positive-root polynomial. If z≥k, u≥s. Its trace-minus-degree is R−r1−(d²−1)(z−k). The same three-log scalar inequality (nonnegative sum) gives
r1−R≤−(d²−1)(z−k),
which is stronger than merely r1≤R.

The constant coefficient of this polynomial in absolute value is pdet(AᵀA)/d^{2u}. The Gram pseudo-determinant is the sum of squares of maximal rank minors of A, hence divisible by 2^{2Σv_i}. After also stripping t−1 factors, the absolute constant coefficient is unchanged. Its logarithm is thus at least 2 ln2 max(0,Σv_i−bu). In the audited three-log proof, the coefficient of ln x is .512; retain this known nonnegative resultant term rather than dropping it. It adds the extra energy-minus-rank charge C0=1.024 ln2 max(0,Σv_i−bu), independently of the separate P(d²) estimate. Consequently the exact joint bound for all cases is
r1−R≤c_d m−(d²−1)(z−k)_+−C0.
For d4, c_d<1.814=907/500, so the proven q34 b1≤1.01 class applies whenever m≤(5/907)R (or the more conservative m≤R/182). The P(0) charge weakens this sufficient condition further when C0>0. These refinements retain genuine integer information, but no all-q34 exclusion follows without controlling the actual Smith data.

## 6. Algebraic multiplicity strengthens the joint rank resource

Let a be algebraic multiplicity of −d for A, a≥s. Keep actual u=s−k+z multiplicity of d² in Gram; strip all these exact roots and all zero roots. If a>u, the product of the largest a−u remaining squared singular values is ≥d^{2(a−u)}. Indeed the original product of the top a singular squares is ≥d^{2a}, by exterior power triangularization even for defective −d. If the (a−u)-th remaining root is ≥d², the claim is immediate. Otherwise all u exact d² roots removed were among the original top a, since fewer than a−u remaining roots reach d²; dividing their product d^{2u} proves the claim. If a≤u take empty product and no charge. Applying the audited three-log Jensen argument to the residual roots gives
R−r1+(d²−1)(s−u) ≥ (d²−1−c_d)(a−u)_+ + C0,
where C0 is the Smith product charge in §5. Since d²−1−c_d>0 for d≥2, discarding the plus truncation and rearranging gives the simpler universally valid joint constraint
r1−R+(d²−1−c_d)(a−s) ≤ c_d(k−z) − C0.
Retain the previous stronger nontruncated endpoint when a<u. In particular when d4, m=k−z=1 and rank excess r1−R=1, this forces a=s (no −4 Jordan defect), even if k>1. This strengthens the direct rank and Gram charge with the same algebraic-defect variable already used in higher-power group bounds. It is not a new generic q34 result.
