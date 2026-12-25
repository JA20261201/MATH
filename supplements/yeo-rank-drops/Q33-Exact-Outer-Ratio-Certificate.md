# Exact q33 outer-ratio certificate with coupled nil-volume resources

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem.** At d=4,q>=33, saturation E>=16h holds for all dimensions and drop counts, whenever R>0 and b1<=.9 or b1>=1.12. The intervening .9<b1<1.12 remains outside this theorem. Two complete exact outer-domain forests independently replayed. No added Lean claim.

## Setup and exact compact prechecks

Use the [unrestricted q34 reduction](Q34-Unrestricted-Saturation.md) at q=33, d=4, with R=E−16s, H=h−s, b_j=rank X^j/R, g=(a−s)/R, eta=||U||²/R, A0=1−eta, tau=tr X/R, j0=rank N/R and v=||N||²/R for the zero-primary of X. In the potential below-saturation branch h>a, E<=16h, both transferable ranks are positive and req_j=(33−2(j−1))ln2/16. All previous q34 integer transfer, singular-volume and primary group lemmas remain applicable with q1=33,q2=31; no prior q34 domain exclusion is reused at weaker precision.

The [compact-domain theorem](Q33-Compact-Outer-Domain.md) gives b1 in [.7,1.46], b2 in [.45,1.3], eta in [0,.26], |tau|<=1.15. Every candidate has b2<=b1 and |tau|<=sqrt(A0 b2). The code sets Q1=33,Q2=31 explicitly, changes both T_j=q_j/32, chi_j=1+8ln2/q_j, K4_j, correlated spectral coefficients and cheap-dual constants. The normalized spectral constants are sharpened to C1=.8894,C2=.8813 from alpha=1.38,beta=1.439, Gamma_j=2+8alpha/q_j; exact rational prechecks verify C_j Gamma_j ln2>beta and exceptional slack 2 C_j−(1+2alpha)/(2Gamma_j)>.9>C_j*.012/.665. The older q35 spectral prechecks are retained as additional checks. No dimensional assumption.

## Main new exact rows

Continue the raw unfiltered volume caps U1raw,U2raw and all correct [q34 split/weighted reverse integer bounds](Q34-Unrestricted-Saturation.md), taking maxima of alternative lower bounds on actual L1,L2 and subtracting each exactly once from its respective raw transfer. As in q34, adaptive A2=top-r2 energy uses the corrected first-power budget and positive horizons only (never terminal step zero with that second-rank cap).

Let delta_raw=U1raw−req1 and Huni=(b1/2)ln(A0/b1). The actual normalized X log-volume satisfies lambda0>=Huni−delta_raw+L1. After a rigorous lower on L1 is subtracted, delta=U1−req1 bounds the first nil entropy loss. The independent [all-power pdet](All-Power-X-Pseudodeterminant.md) also yields lambda0>=−2ln2*(m/R)−eta/32 where m=max(s−u,0) and u is actual Gram root16 multiplicity. Max these lower bounds on lambda0; no sum.

### Cross-rank cap and ordinary nil row

The actual common discriminant B<=2L1+4(ln2)p0+eta/16, where p0=rank U0/R. From the [skew entropy](Kernel-Discriminant-Torsion-Penalty.md) p0 ln(p0/eta)<=2L1. From the [total cross-rank entropy](Total-Cross-Rank-Discriminant.md) kappa ln(kappa/(4eta))<=B. At eta=0 the cross rank is zero. At positive eta, use finite rational tangents with rho powers of 2:
- p0<=(2 L1_upper+rho eta_upper)/(1+ln rho).
- kappa<=(B_upper+rho eta_upper)/(1+ln(rho/4)), when denominator positive.
Each finite family is independently valid, so take the minimum. L1_upper=U1raw−req1 (after checking nonnegative). In addition [complementary projected rank](Complementary-Active-Cross-Rank.md) gives kappa_E+b2<=1−eta0+(3/ln2)L1−2a0 L2, where 2a0=1/(2ln2)+1/2. Since kappa<=kappa_E+p0, use that upper too (eta0 dropped, L2 replaced by valid direct lower). This bounds m/R from above; no assumed universal numerical cap.

Using this cross-rank cap and lower lambda0, the [full Gram negative-part](Q33-Gram-Negative-Part.md) and [signed Schur nil-deficit](Q33-Signed-Schur-Nil-Deficit.md) inequalities give independent upper lines of form j0<=v+constant. The signed row uses c=1.55, log coefficient2.6, and epsilon=.5, replacing eta0,etaE by the common upper eta with coefficient max(.72/15,.72*16/225+1.44/15). This costs only the single total eta, not both components. The [active rational Gram](Active-Rational-Gram-Nil-Deficit.md) alternatives also give j0<=v+(1−b1+1.55eta+4.04L1_upper)/1.55 or their lambda0 form. The ordinary norm-aware q33 necessity uses the [original-to-X nil outgoing energy bridge](Q33-Nil-Energy-Deficit.md): 928j0−850(v+eta_N)>=107(1−16g), eta_N actual nil cross energy; dropping eta_N weakens it. After choosing an upper envelope a v+b for j0, add the necessary affine lower constraint [-1712,850−928a,928b−107] in g,v,RHS coordinates.

### Actual nil coupling cancellation and coupled entropy

In the [active rational Gram proof](Active-Rational-Gram-Nil-Deficit.md), with c=1.55, C=4.04 and actual deficit Delta_N=j0−v−eta_N, we have c Delta_N+(c+1)eta0<=1−b1+C L1. Also c Delta_N+(c+1)eta0+2.6lambda0<=1−b1+1.44L1. Drop nonnegative eta0. An actual q33 candidate must satisfy Delta_N>=(1−16g)/32 and 78j0+850Delta_N>=107(1−16g); these combine with both active inequalities. Convex cancellation of L1 using lambda0 lower gives c Delta_N<=1−b1+2.02(delta_raw−Huni). The stronger [half-resultant scalar](Half-Resultant-Active-Nil-Deficit.md) gives another such cancellation c=1.54 and coefficient1.835. These are separate lower constraints and both may be retained.

For first nil entropy, every mu>0 gives
```math
 2L_1+\mu j_0\le2\delta_{raw}+b_1\ln(1+(e^\mu-1)v/A_0).
```
Combine with the actual active determinant lower (with eta bound if using j0−v) to produce new upper lines and the following separate necessary global rows. Set M=C/2,K=850/c,B0=1−b1+C delta_raw. With log tangent ell(v) (rational positive anchor as in original entropy proof),
```math
 c/32-cg/2\le B_0-M\mu j_0+M b_1\ell(v),\quad
 107-1712g\le(78-KM\mu)j_0+K(B_0+M b_1\ell(v)).
```
For mu>=1/2 both j0 coefficients are nonpositive. Substitute the independent necessary lower j0>=(107−1712g+850v)/928, giving ordinary affine necessary rows in g,v. Taking a max of lower determinant resources does not add penalties. In these coupled rows delta_raw is raw, not already charged by any L1 estimate.

### Weighted two-power propagation

The [weighted nil-volume theorem](Weighted-Nil-Volume-Propagation-Q33.md) uses the common actual L1>=L_N from the canceled nil bound and L1>=L2−Htop2 from reverse propagation. A convex combination t∈[0,1] and raw transfer gives lambda0+t Htop2 >= Huni−delta_raw+(1−t)L_N+t L2. Here Htop2 is normalized top-r2 singular log-volume; actual L2 is bounded below independently. Partition the positive X singular spectrum by counts b1−j0, j0−ell, ell, where ell=b1−b2. Bottom j0 energy<=v. Weighted AMGM tangents with alpha>0,k>alpha, coefficients alpha,k,(1+t)k give
```math
2(\lambda_0+t Htop2)\le(1+t)[\alpha A_0+(k-\alpha)v-b_1(1+\ln\alpha)-j_0\ln(k/\alpha)]
+\ell[t(1+\ln k)-\ln(1+t)].
```
Use selected positive rational anchors. When t=1 this produces additional upper lines j0<=a v+b with adaptive L2 lower from the current valid top-r2 energy cap. For global rows use t in {1/4,1/2,3/4,1}, alpha,k fixed rational, direct L2 lower, and substitute the norm-aware lower on j0 when the resulting coefficient is positive. In parallel use the stronger normalized orbit group constants C*=2.0761, Gamma=642/275, T=963/400, whose upper validity follows C* ln2>1.439. Then (Gamma−C*)j0+C*Delta_N>=(T−C*)(1−16g), and direct and weighted rows follow by the same algebra. All coefficients use outward interval signs; no optimized floating point decision used.

Global row preprune merely performs the original exact Fourier–Motzkin elimination on the independent rows g>=0,16g+v<=A0,v>=0 and the new necessary g,v rows. It is followed by the full existing envelope-dependent exact FM system; this optimization does not remove required candidates.

The compact and structural arguments above are independently audited. ## Complete exact outer-domain replays

The fresh low-ratio root is [.7,.9]×[.45,.9]×[0,.26]×[-1.15,1.15], because b2≤b1; the high-ratio root is [1.12,1.46]×[.45,1.3]×[0,.26]×[-1.15,1.15]. The original compact prechecks and rank/trace clamps imply every actual candidate in the stated theorem is in one of these roots. Both start from a single complete root, no previously incomplete prefix or checkpoint is a proof premise. All arithmetic uses exact outward fixed-point BigInt with validated log/exp tails and exact integer square roots, no floating optimization for pruning. Closed midpoint bisections preserve coverage. No pending boxes or tiny failures are allowed by final assertions.

| Domain | Visits | Splits | Terminal leaves | Pending |
|---|---:|---:|---:|---:|
| b1≤.9 | 19,453 | 9,726 | 9,727 | 0 |
| b1≥1.12 | 57,885 | 28,942 | 28,943 | 0 |

Native Node and independent hosted V8 exact full-root results match every proof-bearing field. See [low exact source](evidence/q33-low-ratio-coupled-exact.js), [native low receipt](evidence/q33-low-ratio-coupled-exact.log), [hosted low receipt](evidence/q33-low-ratio-coupled-hosted.json), [high exact source](evidence/q33-high-ratio-coupled-exact.js), [native high receipt](evidence/q33-high-ratio-coupled-exact.log), [hosted high receipt](evidence/q33-high-ratio-coupled-hosted.json). The independently audited final source differs from the q33 parameterization only in the described stronger necessary resources, compact prechecks, initial roots and completion assertions. All three tree counts and histograms are exact: visits=2*splits+1, terminal count=splits+1. Earlier broad incomplete scans and synthetic point screens are not used to establish these domains.

Replay separately with `node evidence/q33-low-ratio-coupled-exact.js` and `node evidence/q33-high-ratio-coupled-exact.js`. SHA-256 source digests:
- low: `5be641dbc6d252387f135534e3cbacbe939b6b4c9d1f53bf4bf762afe075611a`
- high: `f27acc90d8c7d5c05f93cdb9b660682b4f3526f507b1688d23fbea3ea14f15c0`.

These two proofs, together with the reducing and positive near-reducing subclasses, substantially restrict actual q33 counterexamples. We do not claim that the central ratio interval is closed, that the ideal q32 cutoff holds, or that this constitutes a peer-reviewed or fully Lean-checked theorem.
