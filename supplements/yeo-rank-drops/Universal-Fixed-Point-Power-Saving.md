# Fixed-point trace improvement: additive overhead O(d^(6/7)/b^(1/7)+b²)

JA20261201 and GPT · 25 December 2026 (UTC+8) · Independent research · Unreviewed, no priority claim.

Complete ordinary-mathematics strengthening of the independently reviewed polynomial-saving adjacent-power theorem. It is a separate note extending the [earlier polynomial-saving result](Universal-Sublinear-Precision-Gap.md). No individual finite q claim or Lean verification. Independent mathematical audit passed.

Let d=2^b with b≥300 (ell=ln d>200). Define
K_d=1+128 d(d ell)^(−1/7),
B_*=(1/2)ln(d²+K_d), c_*=K_d/[2(d²+K_d)], L_*=B_*−c_*,
m=floor(2L_*)/2, j=2m−1.
Then q≥(j+1)b+ceil(d²B_*/ln2) suffices for unrestricted saturation F_k=d²k (all n≥k), giving
q_suff=bd²+O(d^(6/7)/b^(1/7)+b²).
The proof obtains this explicit exponent by a trace self-consistency inequality, not an indefinitely iterated estimate.

Use notation, group, entropy and discriminant proofs from [Universal-Sublinear-Precision-Gap.md](Universal-Sublinear-Precision-Gap.md) and [Quotient-Chain-Nil-Entropy.md](Quotient-Chain-Nil-Entropy.md). Assume E<d²h, so R<d²H. Four powers i=j−1,j,j+1,j+2 have strictly positive rank and normalized transfer lower >B_*≥ell because q−(j+1)b≥d² B_*/ln2. Since K_d≤1+128d, B_*−ell≤65/d, L_*≥ell, the chosen m∈[ell−1/2,ell+65/d]. All i≥ell.

## A. Establish initial small eta using coarse wide bracketing

The old nuclear baseline base is B0=ln(d+1), c0=1/[2(d+1)], L0=B0−c0∈[ell,ell+1/d]. Set epsilon0=B0−ell≤1/d. For i_−=j−1 and i_+=j+2, normalized powers m_−=(i_−+1)/2=m−1/2, m_+=m+1. Slopes a=L0−m_− and a'=m_+−L0 are in [1/3,2]: lower ≥1/2−65/d and 1/2−1/d respectively, upper ≤1+65/d. So the entire wide-bracket argument of the earlier theorem applies with these indices. For clarity, coarse rank .5<x,y<2 follows from m_i f(rho)<2|rho−1|+1/d, m_i≥ell−1. If interval [y,x] misses1, distance s≤3epsilon0. Both excess budgets ≤7epsilon0+2Delta. When Delta≥7epsilon0, second top energy loss forces Delta/[x(1−u)]≥ell/24>8, first KL loss exceeds 3Delta, contradiction. Thus Delta<7epsilon0 and intermediate rho_j,rho_{j+1} within 10epsilon0 of1. Old unfiltered baseline U_j−ell≤21/d and eta saving (j/2)rho_j ln(1−eta)≤−j rho_j eta/2 give eta≤84/(d ell). These arguments are identical to already audited wide-bracket proof, except 65/d instead of 25/d in choice of m; both slopes still in [1/3,2].

## B. Use actual tau to obtain a trace-dependent rank closeness

Let tau=tr X/R, t=max(0,tau). Cauchy trace on invariant W_i gives t≤sqrt(A0 rho_i)≤sqrt2<2 because coarse normalized ranks ≤2. For every power i in the bracket use orthogonal stacked upper with actual trace-dependent K_tau=1+2d t. Bottom nuclear scalar is no larger than
S(eta)=sqrt[(1−eta)(d²+(K_tau−eta)Z)]+eta sqrt Z, Z=1/rho_i∈[1/2,2].
As previously proved, S decreases in eta, derivative ≤−d²/(2sqrt(d²+2K_tau))+sqrt2<0 since K_tau≤1+4d and d huge. Also S²≥(1−eta)d². The A0 saving cancels stacked penalty because i≥ell>200 and eta<.01. Thus normalized upper is bounded by
[.5 ln(d²+K_tau Z)+(i+1)ln Z/2]/Z,
with every top-rank grouped KL loss preserved (we only drop the A0 factor after using it to absorb the stack penalty).

Define B_tau=.5ln(d²+K_tau), c_tau=K_tau/[2(d²+K_tau)], L_tau=B_tau−c_tau, epsilon=B_tau−ell. By elementary log inequalities,
1/(4d²)≤epsilon≤t/d+1/(2d²)≤3/d,
and ell≤L_tau≤ell+3/d. Lower bound uses K_tau≥1 and ln(1+d^−2)≥1/(d²+1)≥1/(2d²). Tangent of the sharpened log at Z=1 gives scalar upper c_tau+rho_i(L_tau−m_i ln rho_i).

Reapply the exact wide-bracket rank argument with B_tau,L_tau,epsilon instead of B0,L0,epsilon0. Slopes remain in [1/3,2]: a≥1/2−65/d, a'≥1/2−3/d, uppers ≤1+65/d. All lower transfers >ell=B_tau−epsilon; coarse ranks [.5,2] already available. The same entropy calculation forces x−y<7epsilon, and interval distance ≤3epsilon, so |rho_j−1|≤10epsilon. The sharpened scalar excess U_j−ell≤epsilon+2*10epsilon=21epsilon.

## C. Norm-rank estimate yields self-consistency

Take rho=r_j/R and normalized nil rank z=J_j/R, v=nil-primary energy/R. Apply the quotient-chain all-j entropy (not simultaneously adding the top-singular KL penalty) to the sharpened U_j; this is valid because its derivation retains every factor's A0 rank-volume bound and only cancels the A0 factor with the stack penalty. Then delta=U_j−req_j≤21epsilon and
z−v≤|rho−A0|+sqrt(rho δ/j)≤10epsilon+eta+sqrt(42epsilon/ell).
Let u=sqrt(epsilon/ell). Since epsilon≤3/d and d≫ell, epsilon*ell≤1, so 10epsilon≤10u. Also epsilon≥1/(4d²) gives u≥1/(2d sqrt ell); initial eta≤84/(d ell) implies eta≤(168/sqrt ell)u≤12u, because ell≥200 and 168²<144*200. Finally sqrt(42epsilon/ell)<7u. Thus z−v≤29u≤32u.

Use the same norm-aware characteristic and rank resources from the earlier theorem: C≤1+1/(d ell), odd spectral energy y≤z−v+(C−1)x≤33u (1/(d ell)≤u), normalized even energy-over-degree w≤(1−rho)+z−v≤42u. Both nonnegative. Here ell>200, d=e^ell implies u≤sqrt(3/(d ell)) so w<1/4 and epsilon/ell≤1/256 (e.g. d≥2^300 suffices).

The discriminant trace lemma from the earlier note gives
t=tau_+≤7 w^(1/4)+y ≤7*42^(1/4)(epsilon/ell)^(1/8)+33(epsilon/ell)^(1/2)
≤26(epsilon/ell)^(1/8).
Last inequality: 42^(1/4)<3, (epsilon/ell)^(3/8)≤1/8, so coefficient <21+33/8=25.125<26.

Combine with epsilon≤t/d+1/(2d²). If t≥1/d, then epsilon≤3t/(2d), yielding t^8≤26^8*3t/(2d ell), so
t^7≤(3/2)26^8/(d ell)<64^7/(d ell).
The strict exact integer comparison is 3*26^8 < 2*64^7 (verified). If t<1/d, t≤64(d ell)^−1/7 is immediate from d^6≥ell. In all cases
t≤64(d ell)^−1/7.
This is the fixed point: actual trace determines the available precision excess, which determines rank closeness and entropy cost, which bounds the same trace. No bootstrapping limit or unverified asymptotic inference is needed.

## D. Close by final adjacent powers

The resulting A0+2d t≤K_d−eta with the declared K_d=1+128d(d ell)^−1/7. Thus the sharpened stacked volume argument now yields both j and j+1 fixed tangent uppers c_*+rho_i(L_*−m_i ln rho_i), while their lower transfers exceed B_*=c_*+L_*. Apply the already audited adjacent-power entropy contradiction (m≥3), preserving grouped singular volume loss through the stack cancellation exactly as in earlier proof. This contradicts E<d²h.

Therefore saturation at q≥(j+1)b+ceil(d²B_*/ln2). Since d²B_*/ln2≤bd²+K_d/(2ln2)=bd²+O(d^(6/7)ell^(−1/7)) and (j+1)b=O(b²), the claimed bound follows. Diagonal deletion realizes d²k; all dimensions and rank deficits are covered. Independently reviewed.
