# Unrestricted quarter-grid q≥36 saturation: a rank–norm dual proof

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

This improves the [q37 joint-volume proof](Joint-Volume-Interval-Certificate.md) by combining the [norm-aware truncated torsion theorem](Norm-Aware-Truncated-Torsion.md) with a nilpotent rank-volume split and a third linear resource bound. It is an exact computer-assisted proof for d=4, all n and k, at the stated precision; lower precisions and the full general conjecture remain open.

## 1. Setup and assumptions

As usual C=4I+A with A integral, E=||A||²_F, h number of Smith factors divisible by N=2^(q+2) counting zero, s=true real nullity, H=h−s. In orthogonal coordinates ker C and its complement write A=[−4I U;0 X], C=[0 Y], Y=[U;4I+X], u_A=||U||²_F, R=E−16s=u_A+||X||²_F. If H=0 conclusion E≥16h is immediate. Suppose E≤16h and h>a, where a is the algebraic multiplicity of −4; then H>0 and R≤16H, toward contradiction at q=36 (larger q follows by modulus monotonicity). If R=0 transfer target ranks zero contradict H>0 at this precision. Put η=u_A/R.

Use **both** j=1,2 polynomial left multipliers L_j=Aᵀ A^j, L'_j=Aᵀ A^j(A−I). As in the [q38 proof](Stacked-Volume-Threshold.md), ker L_j=ker A^j and ker L'_j=ker A^j(A−I), since image of the polynomial lies in im A where Aᵀ is injective. Consequently torsion transfer has 2-primary kernel killed by 4^j, since the extra evaluation factor −5 is odd. Thus each of coker(L_j C), coker(L'_j C) has torsion order with log at least (q+2−2j)H ln2. Under R≤16H their normalized log torsion must be at least
req₁=36 ln2/16, req₂=34 ln2/16.
All four targets have positive rank, as rank zero target has trivial torsion. Their nonzero singular product bounds their torsion order (gcd of maximal minors).

Let W_j=im X^j, r_j=dim W_j, b_j=r_j/R, z_j=1/b_j. The unfiltered target has rank exactly r_j because Y is injective, and Y W_j⊂im A by C A^j=A^j C. Here b₁≥b₂>0. Define T=tr X; trace of X|W_j=T since the quotient X-space/W_j has nilpotent operator. Let τ=T/R.

## 2. Compact domain and baseline cutoff

The ordinary unfiltered bound discarding η savings is f_j(z)=[ln(4+√z)+((j+1)/2)ln z]/z. Concavity gives ln(4+√z)≤ln5+(z−1)/10, hence f_j≤g_j=.1+[ln5−.1+((j+1)/2)ln z]/z. Its derivative numerator is ((j+1)/2)−ln5+.1−((j+1)/2)ln z, strictly decreasing. Exact interval prechecks verify g_1 at z=1/3 and 5/4, and g_2 at z=1/2 and 2, strictly below the corresponding req lower, with positive derivative at left and negative derivative at right. Thus b1∈[4/5,3], b2∈[1/2,2]. For η≥.14, j2 baseline including 1−η factor is bounded by .1+1.5 exp((2 ln(4.3)−.2)/3−1), strictly below req2 by exact precheck. Therefore η∈[0,.14]. Finally |tr X|≤√(r2 (R−u_A)) by trace Cauchy on W2; hence |τ|≤√((1−η)b2)≤√2<1.5. These establish the compact initial box and clipping constraints in the certificate.

## 3. Trace-sensitive unfiltered bounds

On W_j put M=X|W_j. The bottom P of AᵀY|W_j is Xᵀ|W_j(4I_W+M)+UᵀU_W, and top Q=−4U_W. By Cauchy nuclear ≤ Frobenius product,
||P||_*≤sqrt((R−u_A)(16r_j+8T+R−u_A))+u_A, ||Q||²≤16u_A.
The [stacked-volume lemma](Stacked-Volume-Threshold.md) yields vol_r([P;Q])≤α^r exp(e ||Q||²/(2α²)) for α≥||P||_*/r. (Here e=exp1, not correction energy.) Choose α=√z S where
S(η,τ,z)=sqrt((1−η)(16+(8τ+1−η)z))+η√z.
The square-root argument is nonnegative for actual matrix, since 16r+8T+||M||²=||4I_W+M||² and replacement ||M||²≤R−u_A can only increase it. Zero/nuclear degeneracies can use the baseline; positive rank target means actual stacked volume nonzero.
Exterior product of X^j contributes at most ((1−η)z)^(j r_j/2). Consequently the normalized unfiltered upper U_j is the minimum of two upper bounds:
baseline = b_j [ln(4+√z)−((j+1)/2)ln b_j +(j/2)ln(1−η)];
stack = b_j [ln S−((j+1)/2)ln b_j +(j/2)ln(1−η)+8eη/S²].
If S lower interval not positive checker simply uses baseline.

## 4. Joint top-energy allocation (eliminates another variable exactly)

Let singular values of X in descending order σ₁,…,σ_{r₁}>0, and u=(∑_{i≤r₂}σ_i²)/(R−u_A). Then u∈[p,1], p=r₂/r₁=b₂/b₁, by ordering. For X² r₂-volume, exterior product of top r₂ σ squared and AM–GM improve the unfiltered j2 bound to U₂+b₂ ln u. For X r₁-volume, compare AM–GM on first r₂ and remaining r₁−r₂ factors separately. Relative to uniform energy bound this reduces unfiltered j1 by
c₁=(1/2)[b₂ ln(u b₁/b₂)+(b₁−b₂)ln((1−u)b₁/(b₁−b₂))]
=−(b₁/2) KL(p||u),
where KL(p||u)=p ln(p/u)+(1−p)ln((1−p)/(1−u)). If r₁=r₂ then p=u=1 and correction is zero (continuous convention).
Necessary u≥exp((req₂−U₂)/b₂) whenever U₂≥req₂; if U₂<req₂ already contradiction. For a rectangular box, let U₂^hi be an outward upper bound, req₂^lo lower, and b₂^lo lower. Since req₂^lo−U₂^hi≤0, get rigorous u_min=exp_lower((req₂^lo−U₂^hi)/b₂^lo). Let p_max=min(1,b₂^hi/b₁^lo). If u_min>p_max, then KL(p||u)≥KL(p_max||u_min): KL decreases in p and increases in u for 0<p<u<1; these scalar monotonicity bounds also have a [separate Lean verification](high-precision-lean/BernoulliKL.lean). Thus U₁^hi−(b₁^lo/2)KL_lower<req₁^lo prunes. This uses no unverified monotonicity in the matrix itself. Checker clips u_min to 1−1/S_fixed to avoid the endpoint 1 (conservative).

## 5. Filtered bounds and elimination of filtered ranks

Use the filtered polynomial p(X)=X^j(X−I); let K=ker p(X). Since K invariant, its restriction X|K has only eigenvalues 0 or 1, and its eigenvalue-1 primary component consists exactly of ker(X−I), because on that primary component X^j invertible and p(X) kills exactly the kernel. Let g_1=dim ker(X−I). Thus trace X|K=g_1 and squared Frobenius energy of X|K≥g_1 by Schur. In the orthogonal decomposition K⊕K^⊥, rank r'=dim K^⊥=rank p(X), and induced operator P_{K⊥}X|K⊥ has trace T−g_1. Accordingly
||(X−I)|K⊥||²_F = ||X|K⊥||²_F + r'−2(T−g_1) ≤ R−u_A−g_1+r'−2T+2g_1.
Since r'=r_j−g_1, this equals R−u_A+r_j−2T = R D_j, D_j=1−η+b_j−2τ.
The identity r'=r_j−g_1 follows by restriction X−I to W_j: all eigenvalue-1 primary space is already in W_j (X^j is invertible there), and ker(X−I)|W_j dimension g_1. The image W'=im p(X) is invariant. Trace of X|W' = T−g_1: quotient W_j/W' is identity of dimension g_1, quotient full space/W_j nilpotent.
Factor the filtered target on K^⊥ as AᵀY|W' · (X|im(X−I))^j · (X−I)|K⊥. This is valid since im(X−I) invariant and final X^j image is W'. X energy on that space is ≤R−u_A; deliberately discard the stronger R−u_A−g_1. Therefore r'-volume of the middle factor ≤((1−η)z')^(j r'/2), z'=R/r'>0, and first-applied factor ≤(D_j z')^(r'/2). D_j>0 necessary because target rank positive.
For AᵀY|W', same stack estimate as unfiltered with trace ≤T. Replace τ by t=max(τ,0) to ensure coefficient positive. Put
S_f(z')=sqrt((1−η)(16+(8t+1−η)z'))+η√z'.
The stack penalty is ≤8eη/[16(1−η)] because S_f²≥16(1−η), independent of z'. The normalized filtered log bound is at most
[ln S_f(z')+((j+2)/2)ln z'+(j/2)ln(1−η)+.5 ln D_j+eη/(2(1−η))]/z'.
The positive S_f is concave, so ln S_f is concave. Let S₁=S_f(1), c=S'_f(1)/S₁. Tangent at 1, then elementary max over all z'>0 eliminates filtered rank:
F_j=c+(j+2)/2 exp((2ln S₁−2c+j ln(1−η)+ln D_j+eη/(1−η))/(j+2)−1).
The checker discards if F_j^hi<req_j^lo. It uses the weaker trace/energy upper described, not a guessed monotonicity in g_1.

## 6. Nilpotent rank-volume split and norm-aware characteristic restriction

Define g=(a−s)/R, x=X_even/R (sum even irreducible nonzero spectral roots excluding −4), y=X_odd/R (all other nonzero roots excluding excess −4), v=||N||²_F/R, j0=J/R, with N the restriction of X to its generalized zero-primary subspace, J=rank N. Distinct −4 true-kernel quotient preserves zero Jordan data and carries a−s excess −4 eigenvalues. Choose orthogonal coordinates starting with generalized-zero subspace, X=[N U1;0 D], D invertible. Schur energy of D is at least 16(a−s)+X_even+X_odd. Thus
16g+x+y+v≤1−η, all g,x,y,v≥0.
Even root trace bound T_e≤X_even/2 follows ∑|λ−1|²≥m_even from integral f(1) evaluated on even irreducible factors (root1 excluded). Odd root trace T_o≤sqrt(m_odd X_odd)≤X_odd because odd nonzero constant product absolute²≥1 ⇒m_odd≤X_odd. These inequalities include empty sets with zero contribution. Consequently
τ=−4g+(T_e+T_o)/R ≤−4g+x/2+y,
and combining with energy yields
16g+x+v≤1−η, 20g+x/2+v≤1−η−τ.    (A)

**Nilpotent rank-volume split.** X=[N U1;0 D] with N nilpotent rank J, D invertible dimension m; rank X=r1=J+m, ker X=ker N⊕{0}. Restrict domain to (ker N)^⊥⊕dom D. The Gram of these r1 columns has top-left block N1ᵀN1 positive definite, where N1=N|kerN⊥. Its Schur determinant equals det(N1ᵀN1)·det(DᵀD+U1ᵀ(I−P_imN)U1). Thus vol_{r1}(X)≤(||N||²/J)^(J/2)·((||X||²−||N||²)/m)^(m/2) by AMGM. For rank-zero subfactors omit corresponding determinant/product; same bound by endpoint convention. Let p=J/r1=j0/b1, u=v/(1−η)=||N||²/||X||². Relative to ordinary uniform X-volume bound, this adds (−b1/2) KL(p||u) to normalized j1 unfiltered estimate U1. This is independent of earlier top-energy split; either upper bound valid separately. Bernoulli Pinsker KL(p||u)≥2(p−u)² for all [0,1], via ∂_u KL=(u−p)/(u(1−u)), denominator≤1/4, integrate from p to u (either direction); endpoints by continuity/infinity. Since target must have log/R ≥req1, feasibility demands
j0≤b1 v/(1−η)+√(b1 (U1−req1)).    (B)
If U1<req1 ordinary prune. Formula (B) holds even when p≤u directly.

**Norm-aware characteristic lower.** The independently audited [norm-aware theorem](Norm-Aware-Truncated-Torsion.md) says at q36
(36+4α)(h−a)≤c X_even+(2+8α/36)J,
using truncated subgroup selected from h−a high factors and q≥b. Use the audited [richer q33 auxiliary inequality](Rich-Cyclotomic-Spectral-Charge.md) with α=1211/1000 and c=β/ln2<33/16. Put Γ=2+8α/36=10211/4500. Divide the inequality by Γ, then by R and use (h−a)/R≥1/16−g. Because (36+4α)/Γ=18, one obtains
18g+C x+j0≥9/8,
where C=909/1000 ≥ (33/16)/Γ follows by exact integer comparison. Write T0=9/8, k=b1/(1−η), U0=√[b1(U1−req1)]. Inserting (B) gives the necessity
16T0 g+C x+k v≥T0−U0.   (C)

## 7. Third rank-norm resource and exact dual

The norm-aware torsion theorem also established a₂=ν₂ f(0)≥(b/q)(L−bJ), where f is product of even-constant nonzero irreducible factors other than x+d, L=q(h−a) from selected truncated high factors, b=2,d=4,q=36. Hence a₂/R≥2(1/16−g)−4j0/q. For m_e,m_o counts of even- and odd-constant roots, excluding excess −4, summing ln x≤x−1 over squared root magnitudes gives m_e≤X_even−2a₂ ln2, m_o≤X_odd. Because r1=J+(a−s)+m_e+m_o and Schur energy 16g+x+y+v≤1−η, we obtain
b1≤1−η−ln2/4 +(1+8ln2/q) j0−(15−4ln2)g−v.
Let χ=1+8ln2/q, A0=15−4ln2, k_v=χ k−1, K0=b1−1+η+ln2/4−χ U0. Substitute j0≤k v+U0 to get the third resource A0g−k_v v≤−K0. Along with (A) and (C), this yields a finite dual test without new unknowns.
For any nonnegative λ,μ,ν and K=λ+μ satisfying
16K+4μ+A0ν≥16T0, 2K−μ≥2C, K−k_vν≥k,
multiply the three resource bounds by λ,μ,ν. The nonnegative primal g,x,v then satisfy 16T0g+Cx+kv≤K(1−η)−μτ−νK0, or necessarily
K(1−η)−μτ−νK0−T0+U0≥0.
At each rectangular box choose ν from {0,1/16,1/8,1/4,1/2,1,2,4}. Set T'=T0−A0ν/16. Choose K≥max(k+k_vν,(2T'+C)/3,C,4T'/5) with outward upper bounds. If τ interval nonnegative use μ=min(K,2(K−C)); otherwise use μ=max(0,4(T'_hi−K)). All exact where appropriate. Check μ∈[0,K] and all three dual inequalities with outward lower coefficient bounds. If a check fails, skip that ν. Each accepted dual is valid uniformly throughout the box; if its outward upper objective is strictly negative, prune. All signs verified even when k_v could be negative or K0 positive/negative.

## 8. Exact certificate

All scalar operations are rational outward at scale S_fixed=10^9; signed floor/ceil division and integer square root. Log range reduction to [1,2), atanh series 12 terms plus tail <10^−9; exp range reduction to [0,1], degree16 Taylor plus tail <10^−9, squaring and reciprocal as necessary. Exact prechecks verify tails, ln2>.6931, Euler<2.719, normalized c upper, compact domain endpoint/derivative tests and η cutoff. Each box is clipped only using necessary domain conditions with outward rounding. The test tries unfiltered j1/j2, shared-top-energy KL, third dual, filtered j1/j2, all comparing strict outward upper against rigorous lower requirement (or upper dual<0). Otherwise split at integer midpoint on max weighted width [1,1,2,1], ensuring union coverage. Tiny unresolved is failure, unfinished DFS is failure. Equality R=16H is covered because requirement was non-strict and every prune strict. Source was executed exactly on V8:
{"count":432501,"hist":[3,3247,24740,114516,545,505,72695],"left":0,"steps":216250,"cache":200000}.
Terminal counts sum 216251=steps+1, visits count=2*steps+1. Independent spectral and structural mathematical/code audits PASS, The [standalone native replay](evidence/q36-third-dual-certificate.log) independently verifies this coverage. No full Lean claim. Thus no E≤16h with h>a. If h≤a, Schur gives E≥16a≥16h, equality precisely a=h, all other eigenvalues zero, and no off-diagonal Schur energy, so real A=-4P with orthogonal projection P of rank h and 4P integral. By congruence monotonicity lower E≥16h extends to q≥36; diagonal deletion gives F_k=16k attained for n≥k.

[Standalone exact checker](evidence/q36-third-dual-certificate.js). Run `node evidence/q36-third-dual-certificate.js`; the program asserts the full terminal count and zero unresolved boxes. The previous weaker two-resource candidate hit a cap and is not relied upon.
