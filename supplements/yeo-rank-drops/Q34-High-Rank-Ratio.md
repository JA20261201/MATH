# q34 saturation on the high rank-ratio class r1>=1.12 R

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem.** For the integral quarter-grid model d=4, q>=34, the energy satisfies E>=16h whenever R>0 and r1/R>=28/25 (1.12), with the conventional equality classification. Combined with the independently verified [low ratio class](Q34-Rank-Ratio-101.md), a possible counterexample of any dimension must satisfy 1.01<b1<1.12. No unrestricted q34 result is claimed. The result is computer-assisted with exact interval arithmetic, not a new Lean certificate.

## 1. Compact domain and inherited resources

As in [q35 global proof](Rank-Entropy-FM-Q35.md) and [q34 rank-bounded adaptation](Q34-Rank-Bounded-Subclass.md), write h for high Smith factors including zeros, s=dim ker C, a for algebraic multiplicity of -4, H=h-s, R=E-16s, r_j=rank X^j, b_j=r_j/R, eta=||U||²/R, A0=1-eta, tau=tr X/R. If h<=a Schur gives E>=16h immediately; otherwise assume E<=16h and h>a. The first two unfiltered transfer requirements are req_j=(34-2(j-1)) ln2/16. The executable uses strict lower rational values q_j*.6931/16. All upper bounds and entropy/trace/Fourier–Motzkin predicates are the established q34 versions with the [correlated spectral-trace rows](Q34-Correlated-Row-Integration.md).

The compact-domain endpoints are checked exactly in the executable. In the inherited tangent envelope g_j(z)=.1+(ln5-.1+(j+1)ln z/2)/z, z=1/b_j, the caps exclude z outside (1/3,10/7) for j=1 and (1/2,20/9) for j=2 (derivative checks outward). Likewise eta>=1/4 contradicts the j=2 requirement by the published scalar global optimization; trace satisfies |tau|<=sqrt(A0 b2)<=sqrt2<1.5. Starting high ratio root [1.12,3]×[.45,2]×[0,.25]×[-1.5,1.5] therefore contains all relevant feasible points. Clipping uses only b2<=b1 and this trace inequality.

## 2. New volume charges (each determinant counted once)

For each j=1,2 the raw upper U_j bounds normalized log transfer *before* division by D_j. Hence each independently valid lower on L_j=ln D_j/R may be subtracted once. In the exact checker:

- For any outward total energy cap C_j>=A_j+eta_E, direct A-volume AMGM and rational two-log give max(0, b_j ln(b_j/C_j)/2, ln2*(b_j-C_j)) when b_j>=C_j. Otherwise zero is a safe lower. The [integer Gram bound](Direct-Active-Lattice-Volume.md) gives additionally b_j(1-ln L)-C_j/L-8e eta/L² at fixed positive L in the list .65,.75,.85,.90,.95,1,1.1,1.2,1.4,1.6. In replacing eta_E by eta and dropping eta0 explicitly, note the lower increases by at least (8e/L²-1/32)eta0>=0 on these anchors, even without the possible tighter energy-cap gain.
- Let ell_hi be an outer upper on b1-b2; for any integer n>=0 use [ordinary reverse propagation](Reverse-Active-Lattice-Propagation.md): L_j>=L_(j+n)+n*(b_j-A2)/2-ell*n(n+1)/4. Use lower on b_j, upper on A2, ell, and the terminal direct two-log if positive; choose positive n near floor((b_j_lo-A2_hi)/ell_hi). Any positive finite n is valid. In the adaptive first-power call, n=0 must be excluded, because A2 only bounds the second and later ranks; the final source enforces this. If ell_hi=0 and positive rank surplus, equal ranks forever would contradict the reverse lower; the code uses a finite positive impossibility bound. If delta<=0 discards this family.
- [Rational reverse propagation](Reverse-Rational-Two-Log.md) gives the weighted horizon with lambda=(1+ln2)/2. For each n up to 24 (or earlier finite cap based on the rank bound), accumulate outward interval terms lambda^(t-1)*ln2*(b_j_lo-t*ell_hi-A2_hi), including negative terms if present; add lambda^n times a nonnegative terminal direct two-log lower. The maximum over horizons and zero is safe; finite choice does not need to optimize the true expression.
- The first-power bound may alternatively use L2 minus an upper bound on Htop2. All these determinant bounds are related by max, not addition. Initially C_j=1 and A2=A0.

Using an already corrected U1, the audited first-power top-rank KL budget gives an upper uc on u2, the fraction of X energy in top r2 singular values. The loop repeats at most three times, with A2=A0*uc and C2=uc+(1-uc)*eta (this is an upper on A2+eta_E, since eta_E<=eta). Subsequent-rank A_i are no greater than A2. The first-power determinant lower is max of its earlier bound, the new second-power lower minus the new Htop2 upper, and its own reverse horizons with common A2; second-power lower similarly takes max with earlier bounds. Each correction is recomputed from raw U1 or U2; it is never subtracted from an already charged upper. The min of valid corrected uppers preserves validity. Early stopping merely avoids unnecessary tightening. The original KL, nil, entropy and FM budgets then use these corrected uppers, with separate upper/line alternatives exactly as in the audited original. No additional filtered volume loss is introduced.

## 3. Complete exact replay

The [standalone exact source](evidence/q34-high-ratio-weighted-reverse.js) uses the original outward 10^9 scale BigInt arithmetic, verified log and exponential tails, exact lower-envelope and FM elimination, and deterministic weighted midpoint bisection. All prechecks and final forest identities are asserted; cap or tiny unresolved failure cannot masquerade as completion.

```json
{"count":19087,"hist":[0,4842,2,1100,0,1,503,0,3096,0],"left":0,"steps":9543,"cache":200000,"pending":[]}
```

Native Node and hosted V8 exact replay matched every field. See [native receipt](evidence/q34-high-ratio-weighted-reverse.log). There are 9,544 terminal boxes and 9,543 subdivisions. The source starts directly from the complete high-ratio root, with no external checkpoints. Replay with `node evidence/q34-high-ratio-weighted-reverse.js`. Source SHA-256 `ee989cc329709b4fc4a184064a298b1216f0bf934125dbd33bda66cd03e3000b`.

Thus a potential E<=16h,h>a case with b1>=1.12 is excluded; the Schur argument for h<=a and Smith monotonicity prove the stated class. The low ratio class previously covered b1<=1.01, so the remaining unrestricted q34 question is concentrated in the open strip (1.01,1.12). This proof does not assert anything about feasible relaxed points outside the high class, q33 or general d>=8.
