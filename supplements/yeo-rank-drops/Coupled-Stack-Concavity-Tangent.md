# Exact concavity-tangent upper for q33 stacked fU

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Independent bounded interval-certificate optimization. No new algebraic premise beyond the established stacked volume lemma; no full q33 closure claimed by this note.

## 1. Arbitrary fixed stack scalar
For middle matrix bottom P, top Q, simultaneous column basis diagonalizing PᵀP gives by Hadamard
 ln vol([P;Q]) ≤ Σ_i (1/2)ln(σ_i(P)^2+||Qv_i||²).
For every u,v≥0 (not both zero), ln(u²+v)≤2u−2+e v. Proof maximize LHS−e v over v≥0: if u²≥1/e maximum at v=0 is 2ln u ≤2u−2; otherwise maximum at v=1/e−u² is e u²−2≤2u−2 since u<1/√e<2/e (e<4). Zero determinant is trivial. Scaling u=σ_i/L, v=||Qv_i||²/L² proves
 ln vol ≤r ln L+||P||_*/L−r+e||Q||²/(2L²),
for ANY L>0. No threshold L≥||P||_*/r needed for this form. Normalize as in [existing stack](Q33-Exact-Outer-Ratio-Certificate.md) (including exterior power factors), yielding valid upper
 F_j(b,η,τ;L)=b[ln L−1+8eη/L²+(j/2)ln A−((j+1)/2)ln b] + G(b,η,τ)/L,
 A=1−η, K=8τ+A, G=√[A(16b²+Kb)]+η√b.
This is exactly the existing optimized 'better' stack bound before selecting L. Choose rational positive L at any midpoint; do not optimize L over changing variables in differentiation. Continue taking minimum with old fU.

## 2. Separate concavity and monotone trace
For fixed η,τ (A>0), G first radical sqrt(16A b²+A K b) has second derivative −(A K)^2/(4(16A b²+A K b)^{3/2})≤0 wherever radical positive. η√b concave for η≥0, and −(j+1)b ln b/2 concave. Other terms affine in b. Thus F concave in b on the actual positive interval. For fixed b,τ, radical sqrt[b(A²+(16b+8τ)A)] has second derivative −b²(16b+8τ)^2/(4 radical³)≤0 with respect to η (A affine in η), while η√b affine, ln A concave, remaining terms affine. Thus separate concavity in η, not asserting joint concavity.
τ enters only radical in G and increases it for fixed b,η. Therefore substitute upper endpoint τ_hi universally.
Set b0,η0 rational exact midpoint floors. At fixed η, tangent in b:
 F(b,η,τ_hi)≤F(b0,η,τ_hi)+F_b(b0,η,τ_hi)(b−b0).
Then tangent in η at η0 for first term:
 F(b0,η,τ_hi)≤F(b0,η0,τ_hi)+F_η(b0,η0,τ_hi)(η−η0).
Calculate derivatives using H=16b²+Kb, P=√(AH), q=√b:
 G_b=A(32b+K)/(2P)+η/(2q),
 G_η=q−(H+A b)/(2P),
 F_b=lnL−1+8eη/L²+(j/2)ln A−((j+1)/2)(ln b+1)+G_b/L,
 F_η=b[8e/L²−j/(2A)]+G_η/L.
All interval evaluations with preexisting outward integer arithmetic. F_b at b0 over entire η interval; F_η at fixed point. Multiply by signed interval displacements (use full interval product). Sum upper bounds. Need radicand positivity across tangent b path at fixed η,τ_hi: H=b(16b+K), b>0; K independent b. If endpoint 16b_lo+K>0, whole interval positive; in compact root b≥.45,τ_hi might negative, so explicitly check positivity or fallback. Existing test compact/clamp ensures A>0. For η tangent at b0, radicand positivity on whole η interval checked via interval rad.
The implementation checks the radicand strictly positive at the lower b endpoint and over the full eta interval; otherwise it reverts to the previous valid upper bound. The tangent estimates extend to a zero-radicand boundary by continuity, but no boundary derivative is used.
No extra exponent or coefficient approximation beyond existing exact ln/exp/interval arithmetic.

## 3. Coupled two-rank reverse propagation

This is an exact interval-enclosure improvement to the [previously audited weighted/unweighted reverse propagation](Q34-Unrestricted-Saturation.md). No new threshold claim until full domain coverage.

Let b_i=r_i/R and ℓ=b_1−b_2. By nilpotent Jordan rank concavity, successive rank drops are nonincreasing, so for all k≥1,
 b_{1+k}≥b_1−kℓ=b_2−(k−1)ℓ.
For an outer rectangle b1∈[l1,u1], b2∈[l2,u2], ℓ≤ℓ_hi=u1−l2 (clamp valid), the rigorous lower
 rlo(k)=max(l1−kℓ_hi,l2−(k−1)ℓ_hi)
is available when propagation starts from b1. Both candidates affine in k with same slope; their max is likewise an arithmetic progression. In fact when ℓ_hi=u1−l2, second improves first by u1−l1≥0. It removes artificial repeated payment of b1 interval width. For propagation starting at b2 or later without further next-rank parameter, retain old rlo(k)=b_start,lo−kℓ_hi. k=0 is never used for adaptive top-r2 caps.

Use the already audited reverse-lattice resources:
- Ordinary step L_start≥L_next+(b_next−A2)/2, by AM-GM and t ln t≥t−1.
- Weighted step L_start≥ρ L_next+(ln2)(b_next−A2), ρ=(1+ln2)/2 (old two-log rational Gram reverse result).
- For a horizon k≥1, terminal L_(start+k)≥ln2 max(0,b_(start+k)−terminalEnergyCap). Since ranks after first step ≤r2, adaptive A2 and terminal cap valid after ≥1 step; no k=0 terminal assumption.

Each lower b_next replaced by rlo(k) weakens right-hand side correctly (coefficients nonnegative). Weighted accumulate with positive ρ^k unchanged; ordinary sum
  (1/2)Σ_{i=1}^k (rlo(i)−A2_hi)
   = k(rlo(1)−A2_hi)/2−k(k−1)ℓ_hi/4.
Use integer floor of numerator in fixed-point scale. Additional horizon choices from floor[(l2−A2_hi)/ℓ_hi]+1 valid because each horizon is a separate lower; max safe. If ℓ_hi=0, previous positive rank-surplus contradiction retained. If δ=l_start−A2_hi≤0, returning0 always safe. All original j2 calls unchanged; optional next=b2 supplied ONLY two j1 calls in test, once default and once adaptive. No previous k0 error.


## 4. Exact diagnostic replays

Two specific small closed boxes of the central ratio rectangle were tested with unchanged strong12 predicates and with only the concavity tangent added. The combined two-rank propagation is a further independent enclosure improvement, not necessary for these diagnostics. Native Node and independent hosted V8 agreed on the proof-bearing counts and histograms. The [standalone diagnostic source](evidence/q33-stack-tangent-diagnostic.js) asserts exact closure and the four counts; see the [native receipt](evidence/q33-stack-tangent-diagnostic.log).

| Box | Original visits | Tangent visits | Pending after tangent |
|---|---:|---:|---:|
| 1 | 93 | 7 | 0 |
| 2 | 61 | 3 | 0 |

The original boxes are included explicitly in the source. These local results are **not** a cover of the full central rectangle, and they do not establish a new global q33 threshold. Both new enclosures are independently mathematically audited. A complete standalone central replay is separate work. No new Lean claim.
