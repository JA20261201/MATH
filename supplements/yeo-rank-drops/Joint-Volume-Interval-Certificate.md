# Joint two-multiplier interval proof: d=4, q≥37, all dimensions and codimensions

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

The exact BigInt fixed-point checker exhausts 137,003 nodes. Two independent mathematical and arithmetic audits and native Node replays pass. This is a computer-assisted written proof, not an end-to-end Lean proof. The [preceding q38 stack lemma](Stacked-Volume-Threshold.md), [scalar log bound](high-precision-lean/StackedVolume.lean), and [integral left-multiplier transfer](high-precision-lean/TransposeTorsion.lean) are reused.

## 1. Setup and assumptions

As usual C=4I+A with A integral, E=||A||²_F, h number of Smith factors divisible by N=2^(q+2) counting zero, s=true real nullity, H=h−s. In orthogonal coordinates ker C and its complement write A=[−4I U;0 X], C=[0 Y], Y=[U;4I+X], a=||U||²_F, R=E−16s=a+||X||²_F. If H=0 conclusion E≥16h is immediate. Suppose H>0 and R≤16H, toward contradiction at q≥37. If R=0 transfer target ranks zero contradict H>0 at this precision. Put η=a/R.

Use **both** j=1,2 polynomial left multipliers L_j=Aᵀ A^j, L'_j=Aᵀ A^j(A−I). As in q38 proof, ker L_j=ker A^j and ker L'_j=ker A^j(A−I), since image of the polynomial lies in im A where Aᵀ is injective. Consequently torsion transfer has 2-primary kernel killed by 4^j, since the extra evaluation factor −5 is odd. Thus each of coker(L_j C), coker(L'_j C) has torsion order with log at least (q+2−2j)H ln2. Under R≤16H their normalized log torsion must be at least
req₁=37 ln2/16, req₂=35 ln2/16.
All four targets have positive rank, as rank zero target has trivial torsion. Their nonzero singular product bounds their torsion order (gcd of maximal minors).

Let W_j=im X^j, r_j=dim W_j, b_j=r_j/R, z_j=1/b_j. The unfiltered target has rank exactly r_j because Y is injective, and Y W_j⊂im A by C A^j=A^j C. Here b₁≥b₂>0. Define T=tr X; trace of X|W_j=T since the quotient X-space/W_j has nilpotent operator. Let τ=T/R.

## 2. Compact domain and baseline cutoff

The ordinary unfiltered bound from q38, discarding η savings, is
f_j(z)=[ln(4+√z)+((j+1)/2)ln z]/z.
The log tangent ln(4+√z)≤ln5+(z−1)/10 gives f_j(z)≤g_j(z)=.1+(ln5−.1+((j+1)/2)ln z)/z. g_j rises then falls, derivative numerator (j+1)/2−ln5+.1−((j+1)/2)ln z. For j1 its values at z=.4 and z=10/9 are strictly below req₁; the first is on increasing branch, second decreasing. For j2 its values at z=.6 and z=5/3 are strictly below req₂, again first increasing and second decreasing. For explicit rational comparisons use ln2∈(.6931,.694), ln5∈(1.6,1.61), ln(.4)<−.916, ln(.6)<−.5, ln(5/3)<.52, ln(10/9)<1/9. Alternatively the exact checker verifies all four cutoffs directly for the concave β-form of the unfiltered baseline: β[ln(4+β^(−1/2))−(j+1)ln β/2]. Its second derivative is −[ρ+ρ²+2(j+1)]/(4β)<0 with ρ=β^(−1/2)/(4+β^(−1/2)); its value at β=1 exceeds both requirements, so the endpoint comparisons exclude the external intervals. Thus restrict b₁∈[.9,2.5], b₂∈[.6,5/3]. These endpoint inequalities have margins >.01.
For j2 when η≥.12, the same baseline with the X² energy saving 1−η≤.88 yields normalized max .1+1.5 exp((2 ln4.4−.2)/3−1)<1.487<req₂. Thus η∈[0,.12]. Proof e.g. 12-term positive Taylor lower for exp(16/5) gives .1+1.5 ((4.4)^2/exp(16/5))^(1/3)<1.487 by rational cubing.
Finally |T|≤sqrt(r₂ (R−a)) by trace Cauchy on W₂, so |τ|≤sqrt((1−η)b₂)≤sqrt(5/3)<1.3. These are exactly the four initial domain intervals in checker. Counterexample forces all four upper tests to be simultaneously at least their req_j.

## 3. Trace-sensitive unfiltered bounds

On W_j put M=X|W_j. The bottom P of AᵀY|W_j is Xᵀ|W_j(4I_W+M)+UᵀU_W, and top Q=−4U_W. By Cauchy nuclear ≤ Frobenius product,
||P||_*≤sqrt((R−a)(16r_j+8T+R−a))+a, ||Q||²≤16a.
The q38 stacked-volume lemma yields vol_r([P;Q])≤α^r exp(e ||Q||²/(2α²)) for α≥||P||_*/r. (Here e=exp1, not correction energy.) Choose α=√z S where
S(η,τ,z)=sqrt((1−η)(16+(8τ+1−η)z))+η√z.
The square-root argument is nonnegative for actual matrix, since 16r+8T+||M||²=||4I_W+M||² and replacement ||M||²≤R−a can only increase it. Zero/nuclear degeneracies can use the baseline; positive rank target means actual stacked volume nonzero.
Exterior product of X^j contributes at most ((1−η)z)^(j r_j/2). Consequently the normalized unfiltered upper U_j is the minimum of two upper bounds:
baseline = b_j [ln(4+√z)−((j+1)/2)ln b_j +(j/2)ln(1−η)];
stack = b_j [ln S−((j+1)/2)ln b_j +(j/2)ln(1−η)+8eη/S²].
If S lower interval not positive checker simply uses baseline.

## 4. Joint top-energy allocation (eliminates another variable exactly)

Let singular values of X in descending order σ₁,…,σ_{r₁}>0, and u=(∑_{i≤r₂}σ_i²)/(R−a). Then u∈[p,1], p=r₂/r₁=b₂/b₁, by ordering. For X² r₂-volume, exterior product of top r₂ σ squared and AM–GM improve the unfiltered j2 bound to U₂+b₂ ln u. For X r₁-volume, compare AM–GM on first r₂ and remaining r₁−r₂ factors separately. Relative to uniform energy bound this reduces unfiltered j1 by
c₁=(1/2)[b₂ ln(u b₁/b₂)+(b₁−b₂)ln((1−u)b₁/(b₁−b₂))]
=−(b₁/2) KL(p||u),
where KL(p||u)=p ln(p/u)+(1−p)ln((1−p)/(1−u)). If r₁=r₂ then p=u=1 and correction is zero (continuous convention).
The interior monotonicity and nonnegativity of this Bernoulli KL function are separately Lean-verified in [BernoulliKL.lean](high-precision-lean/BernoulliKL.lean). The full interval proof remains computer-assisted.

Necessary u≥exp((req₂−U₂)/b₂) whenever U₂≥req₂; if U₂<req₂ already contradiction. For a rectangular box, let U₂^hi be an outward upper bound, req₂^lo lower, and b₂^lo lower. Since req₂^lo−U₂^hi≤0, get rigorous u_min=exp_lower((req₂^lo−U₂^hi)/b₂^lo). Let p_max=min(1,b₂^hi/b₁^lo). If u_min>p_max, then KL(p||u)≥KL(p_max||u_min): KL decreases in p and increases in u for 0<p<u<1. Thus U₁^hi−(b₁^lo/2)KL_lower<req₁^lo prunes. This uses no unverified monotonicity in the matrix itself. Checker clips u_min to 1−1/S_fixed to avoid the endpoint 1 (conservative).

## 5. Filtered bounds and elimination of filtered ranks

Use the filtered polynomial p(X)=X^j(X−I); let K=ker p(X). Since K invariant, its restriction X|K has only eigenvalues 0 or 1, and its eigenvalue-1 primary component consists exactly of ker(X−I), because on that primary component X^j invertible and p(X) kills exactly the kernel. Let g=dim ker(X−I). Thus trace X|K=g and squared Frobenius energy of X|K≥g by Schur. In the orthogonal decomposition K⊕K^⊥, rank r'=dim K^⊥=rank p(X), and induced operator P_{K⊥}X|K⊥ has trace T−g. Accordingly
||(X−I)|K⊥||²_F = ||X|K⊥||²_F + r'−2(T−g) ≤ R−a−g+r'−2T+2g.
Since r'=r_j−g, this equals R−a+r_j−2T = R D_j, D_j=1−η+b_j−2τ.
The identity r'=r_j−g follows by restriction X−I to W_j: all eigenvalue-1 primary space is already in W_j (X^j is invertible there), and ker(X−I)|W_j dimension g. The image W'=im p(X) is invariant. Trace of X|W' = T−g: quotient W_j/W' is identity of dimension g, quotient full space/W_j nilpotent.
Factor the filtered target on K^⊥ as AᵀY|W' · (X|im(X−I))^j · (X−I)|K⊥. This is valid since im(X−I) invariant and final X^j image is W'. X energy on that space is ≤R−a; deliberately discard the stronger R−a−g. Therefore r'-volume of the middle factor ≤((1−η)z')^(j r'/2), z'=R/r'>0, and first-applied factor ≤(D_j z')^(r'/2). D_j>0 necessary because target rank positive.
For AᵀY|W', same stack estimate as unfiltered with trace ≤T. Replace τ by t=max(τ,0) to ensure coefficient positive. Put
S_f(z')=sqrt((1−η)(16+(8t+1−η)z'))+η√z'.
The stack penalty is ≤8eη/[16(1−η)] because S_f²≥16(1−η), independent of z'. The normalized filtered log bound is at most
[ln S_f(z')+((j+2)/2)ln z'+(j/2)ln(1−η)+.5 ln D_j+eη/(2(1−η))]/z'.
The positive S_f is concave, so ln S_f is concave. Let S₁=S_f(1), c=S'_f(1)/S₁. Tangent at 1, then elementary max over all z'>0 eliminates filtered rank:
F_j=c+(j+2)/2 exp((2ln S₁−2c+j ln(1−η)+ln D_j+eη/(1−η))/(j+2)−1).
The checker discards if F_j^hi<req_j^lo. It uses the weaker trace/energy upper described, not a guessed monotonicity in g.

## 6. Exact finite certificate and arithmetic

Source: [standalone exact checker](evidence/q37-interval-certificate.js). Run `node evidence/q37-interval-certificate.js` from this supplement. [Replay evidence](evidence/q37-interval-certificate.log). Standalone Node script (no dependency). Fixed scale S_fixed=10^9, all intervals have integer endpoints divided by scale. Every add/subtract exact; multiply/divide floor/ceiling all endpoint combinations with signed mathematical floor; square roots use integer floor Newton iteration and ceil separately. ln of a positive scaled endpoint is range-reduced to y∈[1,2) by exact powers 2, then t=(y−1)/(y+1)∈[0,1/3]. It sums 12 terms 2 sum_{i=0}^{11} t^(2i+1)/(2i+1) with outward arithmetic and adds one unit to upper for tail: tail≤2·3^(−25)/(25(1−1/9))<10^(−9). ln2 evaluated at t=1/3 the same way. exp of nonnegative x range-reduced by exact powers of 2 into [0,1], Taylor series degree16, outward arithmetic and add one upper unit: tail≤2/(17!)<10^(−9). Square back; for negative x use reciprocal of positive-exp interval. e bounded above 2719/1000 (plain Taylor plus geometric tail, no need to evaluate exp per box). The proof uses strict comparison to req lower 37*(6931/10000)/16 or 35*(6931/10000)/16. Arithmetic has no floating point in bounds, pruning or subdivision (isqrt uses binary-string length to choose initial Newton upper; its integer termination criterion is exact).
Subdivisions cover the initial four-box. Each box may be clipped by constraints b₂≤b₁, |τ|≤sqrt((1−η)b₂) with outward upper rounding; otherwise test one of the three unfiltered/energy pruning inequalities or two filtered global tangent inequalities. Unpruned box split on max weighted width, weights [1,1,2,1], midpoint floor in integer coordinates ensuring union coverage; rejects if it reaches tiny width unresolved. Exact execution completed:
{"count":137003,"hist":[0,4708,14822,42014,6110,848],"left":0,"steps":68501,"cache":200000}
No boxes left, all checks strict; there are 68,502 terminal boxes, corresponding to all histogram counts, and 68,501 splits. Native Node standalone script asserts the same count and zero unresolved.
This proves every actual candidate parameter vector impossible under q≥37 and R≤16H by exhausting the domain with strict comparisons to lower thresholds. It follows that E≥16h, strictly if H>0. Thus F_k≥16k, and equality is attained by diagonal deletion for n≥k. If E=16k with h≥k, strictness forces s=h=k and R=0, so A=−4P, where P is an orthogonal rank-k projection with integral 4P. The full general b,k conjecture remains open. The finite interval proof is not end-to-end Lean formalized.
