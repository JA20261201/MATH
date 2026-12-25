# Signed ±1 filtered torsion transfer with exact trace tangent

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Ordinary mathematical extension of the audited [filtered transfer](Rank-Entropy-FM-Q35.md). It introduces A+I on the same footing as A−I and avoids clipping the actual trace sign by a concave perspective tangent. No full q33/q32 threshold claim.

Let A integral, d=2^b≥2, C=dI+A, orthogonal split over K=ker C A=[−dI,U;0,X], R=||U||²+||X||²>0, A0=||X||²/R, η=||U||²/R, τ=tr X/R. For j≥1 let W_j=im X^j, b=b_j=dim W_j/R. Fix ε∈{−1,+1}, filter polynomial A−εI. On coker C this acts as −(d+ε), an odd invertible multiplier on all finite 2-primary subgroups. Thus the transfer induced by Aᵀ A^j(A−εI) has kernel killed by d^j on the selected 2-primary group, by the same representative argument as the established A−I filter: Aᵀ injective on im A, and multiplication by A−εI invertible modulo its odd scalar. All earlier finite Smith/order lower bounds apply unchanged.

## 1. Exact filtered rank, energy and stack

Let Z=ker(X−εI), γ=dim Z/R, so Z⊂W_j. Factor X^j(X−εI) via quotient by Z in the orthogonal Z⊕Z⊥ splitting, as in the earlier +1 filter proof. Its rank is pR=(b−γ)R. Assume p>0, as otherwise the transfer torsion image is zero and any positive target impossible. The quotient X_0 has energy ≤R(A0−γ), and the filter X−εI annihilates Z. Its norm on W_j squared divided by R is bounded by
D = A0+b−2ετ
because tr X|W_j=tr X (discarded nil-primary tails trace zero). Thus the filtered power-and-filter factor has log volume upper
p[j/2 ln(A0−γ)+1/2 ln D−(j+1)/2 ln p].
If D≤0 no positive transfer is possible.

On S=im X^j(X−εI), trace of X restriction is R(τ−εγ): multiplication induces isomorphism W_j/Z→S intertwining X, and Z has scalar eigenvalue ε. Orthogonal invariant-subspace Schur decomposition gives ||X|S||²≤R(A0−γ), since the quotient omits γR eigenvalues ε and zero-primary tails, and ||Xᵀ|S||²≤R A0. The established stacked AᵀC bound therefore has normalized bottom nuclear cap
S0(p)= sqrt(A0[d²+(2dτ+A0−(2dε+1)γ)/p])+η/sqrt p.
Use the actual trace sign. Substituting γ=b−p writes
S0(p)=sqrt(A0[D0+B/p])+η/sqrt p,
D0=(d+ε)^2, B=A0+2dτ−(2dε+1)b.
The radicand is nonnegative for every actual feasible p because it upper-bounds a squared Frobenius energy. If the bound is negative there is no feasible p.

For any fixed scalar L>0, the full stacked lemma (not the coarse penalty replacement) gives the total filtered torsion log upper divided by R, omitting only nonnegative primitive kernel denominator,
p[ln L+S0(p)/L−1+e d²η/(2L²)+j/2 ln(A0−γ)+1/2 ln D−(j+2)/2 ln p].
Here e is Euler's number. Replace ln(A0−γ) by ln A0 to weaken; do not change the actual τ dependence elsewhere. These are exactly the earlier +1 stack/quotient formulas with ε carried explicitly.

## 2. Concave tangent removing the unknown filtered rank

Set F(p)=p S0(p)=sqrt(A0(D0 p²+B p))+η sqrt p. It is concave on its positive radicand domain p>0: the second derivative of its first term is −A0² B²/[4(A0(D0 p²+B p))^(3/2)], and the second term also concave. This is valid even when B<0; the positive domain is an interval (D0>0 for d≥2), so the tangent at any interior point bounds all actual feasible p, extending to zero-radicand boundary by continuity.

In the q33 compact domain b≥.45,d=4,A0≤1 and |τ|≤sqrt(A0 b), the anchor p=b has radicand strictly positive since d²b+A0+2dτ≥(d sqrt b−sqrt A0)^2>0. More generally assume a positive anchor (or select any feasible interior anchor). Let
H0=sqrt(A0 b(d²b+A0+2dτ)),
C1=A0(2D0 b+B)/(2H0)+η/(2 sqrt b),
C0=A0 B b/(2H0)+η sqrt b/2.
These are F'(b) and F(b)−bF'(b) respectively. Thus the tangent upper is F(p)≤C0+C1 p for all actual feasible p. The intercept C0 can be negative, with exact sign retained.

Consequently for any fixed L>0 the normalized upper is at most
C0/L + max_{0<p≤b} p [M−β ln p],
M=ln L−1+C1/L+e d²η/(2L²)+j/2 ln A0+1/2 ln D,
β=(j+2)/2.
The strictly concave scalar function has unconstrained maximum at p*=exp(M/β−1) and value β p*. On the stated domain, if p*≤b use this global value, otherwise maximum at b with b(M−β ln b). For interval arithmetic always the unconstrained expression is safe; using endpoint b only if p*≥b uniformly (lower p*≥upper b) gives a further safe tightening. Even when some p in this artificial maximization have negative radicand, enlargement is safe because tangent upper used only on actual p.

L may be any constant per exact interval box; e.g. L=S0(b) optimized as (S0(b)+sqrt(S0(b)^2+4e d²η))/2 when known, or select its outward upper as a fixed rational, and intersect with a few fixed L anchors. Do not let L vary with unknown p without proof. All arithmetic in C0/L has ordinary signs; take interval upper even if C0 negative.

For a simpler alternative dropping actual trace sign in S0 only, replace τ by τ_+=max(τ,0), so effective B'=A0+2dτ_+−(2dε+1)b. For ε=−1 B'>0, S0²≥d²A0, hence using L=S0 and penalty eη/(2A0), the concavity of p ln S0(p) (perspective of concave z↦ln(sqrt(A0(D0+B'z))+η sqrt z)) yields the earlier fF tangent at p=1 with D0=(d−1)^2, B'=A0+2dτ_++(2d−1)b. The full trace tangent above avoids this extra relaxation.

The [code fragment](evidence/signed-filtered-transfer-tangent-patch.js) uses the existing fixed-point primitives; it is a patch, not a standalone full-domain certificate.

## 3. Exact diagnostic, not a claim of new coverage

Using exact fixed-point primitives copied from the published q33 exact outer-ratio source, choose L as outward optimized anchor above and min with {3,7/2,4,9/2,5}. At sample [b1,b2,η,τ]=[1.05,.98,.08,−.15], old +1 fF upper1=1.921294766, new signed −1 full trace upper1=1.676337376 (and +1=1.834693847); old upper2=1.832837295, new −1=1.676233608. Targets are req1≥1.42951875, req2≥1.34288125, so no standalone exclusion. At positive central [1.06,.98,.083,.144], old +1 upper1=1.779653846, new +1=1.738651129; old upper2=1.730030536, new +1=1.675762162. Again these do not by themselves exclude. Negative filter with coarse τ_+ tangent at [1.05,.98,.08,−.6] upper1=1.396481949 below req1, but no assertion older unfiltered tests would not already reject. The two full-trace samples independently reproduce the listed integer-scale values in the [standalone diagnostic](evidence/q33-signed-filter-diagnostic.js) and [native result](evidence/q33-signed-filter-diagnostic.log). Thus these are verified scalar improvements, not a newly proved region. If used in a checker, intersect both signs and all valid upper bounds; never add them or treat a diagnostic as domain coverage.
