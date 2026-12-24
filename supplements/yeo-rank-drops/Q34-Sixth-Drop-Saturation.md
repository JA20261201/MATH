# Exact sixth-drop saturation at q34

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem (independently verified):** d4,q≥34,n≥6, F6=96. Relies on published k≤5 q34 saturation (fifth proof [fifth-drop proof](Q34-Fifth-Drop-Saturation.md)), exact q35 all-k resource simulation, and independently verified generic q34 b1≤1 certificate (source [rank-bounded complement](Q34-Rank-Bounded-Subclass.md), 58,133 nodes, zero unresolved; independently audited and publicly recorded). No unrestricted q34 claim.

Suppose E<96,h≥6, then integer E≤95, s≤5. h≤a immediate Schur contradiction. If h≥7, 33R=33(E−16s)≤33(95−16s)≤512(7−s)≤512H, excluded by published q35 resource simulation. Thus h6. s0 nonsingular Yeo. s≥4 implies H≤2 and same ratio. For s1,H5, R≤77 satisfies ratio (33·77≤512·5); only E94/95 (R78/79) survive. For s2,H4, R≤62 satisfies ratio; only E95,R63. For s3,H3,R≤46 satisfies ratio; only E95,R47. Weak component decomposition: if all component h_i≤5, already verified k≤5 q34 exact contradict E<96. Hence a connected component carries h6 and restricting to it keeps E≤95, with same three residual classes; other h0 blocks have s=0. Take A connected.

## s1: analytic
N=2^36,H5 gives omitted-row determinant 90≤E−p+α(p−4)≤95−p+α(p−4), α=ln(5/4)/ln4<1/6. For p≥6 RHS≤95−6+2/6<90, contradiction; p≤5. A singular SCC B has p_B≤p hence row surplus p_B−1≤4≤10, excluded by published row-envelope theorem (same proof as prior k4 and k5). Handles E94 and95.

## s2: analytic reductions
E95,R63,H4. If a≥3 strict two-log w>13a gives r1=rank A−s≤95−39−1−2=53<63, hence b1<1, excluded by generic q34 b1≤1 theorem. Thus a=s2,g0. Local SCC surplus lemmas W14/W27 (q33 k4 final proof) give w≥28. If w≥30 then r1=93−w≤63, again generic b1≤1. Hence w28 or29.

If w28, r1=65 and all multiplicity −4 occurs in one SCC B with W_B28, other SCCs W0 (signed permutation/unit spectrum or singleton zero). As in q33/k5 W28 reduction, P_A≤256((r1−2)/r1)^r1<256. A≡C mod4 and h6 implies z≥5, since z≤4 would force at least two nonzero Smith factors divisible4 ⇒ gcd maximal minors divisible16 ⇒ P_A≥256. Thus p=w−z+1≤24, p_B≤p, z_B=W_B+1−p_B≥5, P_B≥36 by Cauchy–Binet rank-basis product count. Any high residual orbit with constant divisible4 gives top m+2 Gram product≥4096; tangent log bound
P_B≤4096[(r_B−2−m16^(1/m))/(r_B−m)]^(r_B−m)
for r_B=rank B−2≤65; nonpositive mean and m=r_B impossible. It is increasing in r_B. Exact checkW28At65 in final source evaluates r=65 by floor-root integer brackets, all m1..64 (60 positive means) give <36, max approximate rational upper21.21909 at m24 (independently exact V8). Thus no high orbit. Then V≤m_total and group qH=136≤2J+V≤J+r1≤130 contradiction. Only w29,r1=64 remains.

## s3: analytic reductions
E95,R47,H3. If a≥4, strict two-log w>52 gives r1≤95−53−3=39<47, excluded b1≤1. Therefore a=s3,g0. Strict two-log w>39 gives w≥40, hence r1≤95−40−3=52. If r1≤48, use exact already-published q34 k4 restricted forest (identical R47,H3,g0, normalized req and group; no s dependence), contradiction. Thus only r1=49..52. No stronger local a3 Gram lemma assumed.

## Narrow exact discrete checks
Use exact common J/valuation/norm filter from q33 k4 ([q33 discrete common-primary proof](Q33-Fourth-Drop-Near-Saturation.md)), but q1=34,q2=32 and actual R,H for each case. For each J integer from l=r1−r2 to r1 (J=0 only if l=0, since N nilpotent rank stabilization), J2=J−l, define
V0=max(0,34H−2J,32H−2J2),
a0=max(0,ceil(2H−4J/34),ceil(2H−4J2/32)).
These common lower bounds feed exactly the same verified energy, rank-norm, effective trace, joint correlated and affine entropy constraints. No new analytic predicate beyond q33; simply change q/R/H and root domains. For both, common exact coarse prechecks at b1>.8,b2>.5, η<.2 pass (same baseline tangent at z=5/4,2, eta bound with ln4; req1=34Hln2/R, req2=32Hln2/R). Trace integer m, m²≤R r2. Enumerate r1={64} for s2,R63,H4 and r1=49..52 for s3,R47,H3; integer r2 from floor(R/2)+1 through r1; m from −floor√(R rmax) to positive with m²≤Rr2. η intervals [0,.2]; exact outward floor/ceil arithmetic and subdivisions as prior q33 source.

Hosted exact outputs:
- E95,s2,R63,H4: rootCount3607,count9539,hist=[0,1945,569,1465,99,49,0,0,2446,0],steps2966,left0.
- E95,s3,R47,H3: rootCount9136,count27490,hist=[0,4208,1974,5110,214,144,0,0,6657,6],steps9177,left0.
Both terminal counts = roots+steps and total visited = roots+2steps; no tiny failures, no pending.

Final source [exact final source](evidence/q34-k6-discrete-certificate.js) has unchanged exact main predicates/root domains as the hosted execution, additional standalone exact r65 Gram bound precheck and assertions of expected counts. Native independent replay matched both counts and histograms; mathematical and source audits passed. This source uses no user Windows/Codex. This proves fixed k6 q34 saturation with diagonal deletion and precision monotonicity. No full Lean formalization claim, no unrestricted k theorem.

Native [receipt](evidence/q34-k6-discrete-certificate.log); final source SHA-256 `4e4c1d6fe940cd219c7f2a49109232f65382a00522da43cd6e152659fd258090`. Reproduce with `node evidence/q34-k6-discrete-certificate.js` in this supplement. No additional Lean count.
