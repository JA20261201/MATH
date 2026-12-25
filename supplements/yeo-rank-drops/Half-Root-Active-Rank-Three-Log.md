# Half-root-sensitive rational Gram three-log resource

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary exact structural refinement of the direct active-lattice bound published in [direct active-lattice volume](Direct-Active-Lattice-Volume.md). No unrestricted q34 threshold. The three-log scalar inequality is the previously independently verified one in [three-log Gram resource](Three-Log-Gram-Resource.md).

Let integral A, d≥2, C=dI+A, K=ker C, orthogonal blocks A=[−dI,U;0,X]. R=||X||²+||U||²>0. For j≥1 define K_j=ker(CA^j)=K⊕ker X^j and E_j=K_j⊥, r_j=rank X^j, b_j=r_j/R, D_j=det Λ_{K_j}=det Λ_{E_j}, L_j=ln D_j/R. These are rational subspaces; Λ denotes primitive ambient integer lattice. Let U0=U|ker X, U_E=U|E_1; η0=||U0||²/R, ηE=||U_E||²/R, κE=rank U_E/R. Let A_j be an upper bound on total energy of the first r_j squared singulars of X divided by R. For G=AᵀA, define positive definite rational compression G_j=P_{E_j}G|E_j (A|E_j is injective since ker A⊂K_j). Its trace is ≤(A_j+ηE)R by orthogonal restriction and E_j⊂E_1. Actual trace may be used instead. Rank-zero conventions: all determinant products 1, empty root lists, then no nontrivial lower is asserted.

## 1. Exact rational polynomial and exceptional half roots

Choose integer lattice basis columns V_j of Λ_{E_j}; H=V_jᵀV_j, T=V_jᵀG V_j are positive definite integral r_j-square matrices. The polynomial
F(t)=det(tH−T)=D_j² det(tI−G_j)
has integral coefficients and positive real roots. Write m_j for multiplicity of root 1/2, u_j for multiplicity of root 1 (this u_j is local multiplicity, not the previously normalized energy variable). Gauss's lemma gives exact division by primitive (2t−1) and monic (t−1) factors in Z[t]. Let
Q(t)=F(t)/[(2t−1)^{m_j}(t−1)^{u_j}],
with leading L=D_j²/2^{m_j} positive integer and degree n'=r_j−m_j−u_j. It has no 0,1,1/2 roots. Therefore
∏_{Q roots} λ≥1/L, ∏|λ−1|≥1/L, ∏|2λ−1|≥1/L,
from Q(0),Q(1),2^{n'}Q(1/2) nonzero integers. Empty products apply if Q constant.

The already verified scalar
g(x)=x−1−.512 ln x−.036 ln|x−1|−.085 ln|2x−1|≥0
for all x>0 except 1/2 and 1, with g(1)=0 convention, then gives trace-minus-rank of remaining roots ≥−.633 ln L. Exact half roots contribute −m_j/2, exact 1 roots zero. Thus
tr G_j−r_j≥−1.266 ln D_j−ρ m_j,
ρ=.5−.633 ln2>0.
Equivalently
1.266 L_j ≥ b_j−A_j−ηE−ρ m_j/R.    (1)
This is valid even when many half roots exist. Without a cap on m_j, the leading factor constraint m_j ln2≤2ln D_j reduces in the worst case to the published two-log coefficient ln2, so (1) must be used with actual multiplicity or the rank bound below, and maximized with other valid lower bounds. No summing of alternative determinant penalties.

## 2. Half-root multiplicity controlled by active coupling

Let W⊂E_j be the 1/2 eigspace of compressed G_j, dimension m_j by selfadjointness. If w∈W and P_{K_j}Gw=0, then Gw=G_jw=(1/2)w, impossible for nonzero w since the integral matrix G has monic integer characteristic and cannot have rational noninteger eigenvalue. Thus P_{K_j}G|W is injective, giving m_j≤rank(P_{K_j}G|E_j).

For j1, in K1=K⊕ker X and E1, A|K1=B=[−dI,U0] with image inside K, while A|E1=[U_E;X|E1]. Thus the Gram offblock Θ=P_{K1}G|E1=BᵀU_E, of rank rank U_E since Bᵀ injective. For j≥2 split K_j=K1⊕(K_j∩E1), an orthogonal decomposition whose second space has dimension r1−r_j. Since E_j⊂E1, its offblock to K1 has rank at most rank U_E, and to K_j∩E1 at most r1−r_j. Consequently
m_j/R≤κE+b1−b_j.    (2)
Substitution in (1) gives stronger linear rational Gram resource when κE is small:
1.266 L_j ≥ b_j−A_j−ηE−ρ(κE+b1−b_j).    (3)

## 3. Independent active-rank lattice wedge bound

Θ=BᵀU_E above has integral pairings between domain Λ_{E1} and codomain Λ_{K1}, because G integral. Hence Θ Λ_{E1}⊂Λ_{K1}^*. Let k=rank Θ=κE R. Its image lattice covol is at least 1/D1: indeed for any rational subspace W of K1, det(Λ_{K1}^*∩W)=det(Λ_{K1}∩W⊥)/D1≥1/D1 (projected lattice duality and primitive basis factorization), and Θ image is a sublattice of this dual intersection. Exact rank-volume formula with domain lattice Λ_{E1} gives
vol_k Θ=det(ΘΛ_{E1}) det(Λ_{E1}∩ker Θ)/D1≥1/D1²,
since the kernel lattice is primitive integral, covol≥1. This includes rank zero with empty volume.

On the other hand wedge norm submultiplicativity and AMGM yield, for k>0,
vol_k Θ≤||wedge^k Bᵀ|| vol_k U_E
≤[(d²+||U0||²/k)(||U_E||²/k)]^{k/2},
because BBᵀ=d²I+U0U0ᵀ and the top k eigenvalue sum is ≤d²k+||U0||². Hence
κE ln[κE²/(ηE(d²κE+η0))]≤4L1.    (4)
If κE=0 left value 0; ηE=0 forces κE=0. This is an alternative shared active-rank bound, not an extra additive L1 loss. It does not require the common discriminator J. Together (3),(4) and the published active-cross rank entropy can constrain half multiplicity more directly.

## 4. Exact Smith/resultant boosts

Let Δ=Δ_{r_j}(A), gcd of all rank-r_j minors of integral A. Each rank-r_j minor of A V_j is a sum of integer multiples of minors of A by Cauchy–Binet, hence divisible by Δ. Gram determinant det T is sum of squares of these minors. Thus |F(0)| divisible Δ². Stripping (2t−1),(t−1) leaves absolute constant unchanged. The first three-log product therefore gives log sum ≥2 lnΔ−ln L instead of −ln L. This adds +1.024 lnΔ/R to the RHS of (1) or (3).

For an independent half-evaluation arithmetic boost, let c=corank over F2 of H, i.e. number of even Smith entries of lattice Gram (rank full over Q). More generally let c'=ν₂ gcd of maximal r_j minors of augmented integer [H,2T], which is ≥c (every maximal minor reduces mod2 to a matrix with rank≤r_j−c). Then
F(1/2+t)=2^{−r_j} det(H−2T+2tH).
The coefficient of t^{m_j} in determinant on the right equals 2^{m_j} times sum of mixed column determinants with columns from H−2T and H. Each is divisible by 2^{c'} because columns lie in the integer column span of [H,2T]. Comparing the coefficient of t^{m_j} in F(1/2+t)= (2t)^{m_j}(t−1/2)^{u_j}Q(1/2+t) yields that
2^{n'}Q(1/2) is divisible by 2^{max(0,c'−m_j)}.
Indeed its value is, up to sign, 2^{-2m_j} times the determinant coefficient, and already an integer by integrality of Q. This adds +.085 ln2 max(0,c'−m_j)/R to RHS of (1), independently of the P(0) charge. Replacing m_j by the upper bound in (2) weakens both negative and positive terms, safely. No need to add these to the earlier *two-log* Smith constraint; take max of alternative lower bounds.

## 5. Sharp obstruction to an unconditional better scalar coefficient

The explicit integral d=4 matrix
A=[[-2,2,0],[2,-2,0],[1,0,0]]
has eigenvalues −4,0,0, with nontrivial zero nilpotent chain. E=17, s=1, R=1. A has rank2, r1=1, and K1=ker(CA)=span[(1,−1,0),e3]. Thus E1 is span of primitive v=(1,1,0), D1=√2, A v=e3. Its Gram compression on E1 is exactly λ=.5, so tr G_1=.5 and by the energy split ||U0||²=R−tr G_1=.5. Hence L1=.5 ln2 and published two-log lower ln2(b1−1+η0)=.5ln2 is attained identically. The compression F(t)=2t−1, m=1, c=1, and Δ_1(A)=1. Therefore no purely unconditional increase of the existing ln2 coefficient in this scalar inequality can hold, even for d4 matrix structure. New information must use exceptional-root absence/cap or other coupled structure.

These proofs are ordinary exact mathematics. They do not claim a matrix counterexample to Yeo q34; the explicit small matrix is a sharp example only for the active-lattice coefficient. The new resource is an arithmetic-sensitive lower bound and a coupling rank-volume constraint.

The half-evaluation charge has automatic c'≥c≥m_j: H−2T has rank r_j−m_j over Q, and reduction modulo 2 is H mod2, whose rank cannot exceed the rational rank. Hence the max in §4 is harmless when using actual m_j, though retain it if only an upper bound on m_j is substituted.
