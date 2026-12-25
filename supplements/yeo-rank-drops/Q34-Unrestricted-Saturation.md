# Unrestricted quarter-grid saturation at q>=34

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

**Theorem (quarter grid, unrestricted dimension and drop count).** In the integral matrix formulation of Junho Yeo's [The First Two Rank Drops under a Norm Error and a Divisible Error](https://hexagonmath.org/pdf/2612.05691v1), for d=4 and every integer q>=34, the minimum energy is F_k=16k for every n>=k. The upper bound is attained by deletion of k diagonal entries; equality is precisely the integral orthogonal projection form below. This improves the previous unrestricted sufficient precision q>=35 by one bit. The proof is computer-assisted with exact rational/integer interval arithmetic, and is not an end-to-end formal Lean theorem. It does not resolve q33, the ideal cutoff q=32, other d, or Yeo's entire general problem.

## 1. Reduction

Set A an integral n-by-n matrix, C=4I+A, E=||A||²_F, h the number of Smith entries of C divisible by 2^(q+2) (including zero), s=dim ker C, a the algebraic multiplicity of -4 in A. In the orthogonal splitting of the corrected kernel, A=[−4I_s,U;0,X], R=E-16s=||X||²+||U||², H=h-s. It suffices to show E>=16h at q=34; Smith divisibility gives the result at every larger q. If h<=a, real/complex Schur triangularization gives E>=16a>=16h. Otherwise assume E<=16h and h>a. Then H>0. If R=0, A is −4 times an orthogonal projection and C^2=4C, so finite Smith factors have torsion killed by 4, h=s, contradiction. In the remaining case R>0, r_j=rank X^j, b_j=r_j/R, eta=||U||²/R, A0=1−eta, tau=tr X/R. Both r1 and r2 are positive by the nonzero transfer requirements below.

The [q35 integral transfer proof](Rank-Entropy-FM-Q35.md), specialized as in the [q34 rank-bounded proof](Q34-Rank-Bounded-Subclass.md), gives first two required normalized log torsion budgets req_j=(34-2(j−1)) ln2/16. The exact checker uses strictly smaller rational values q_j*.6931/16. Its compact domain is b1∈[.7,3], b2∈[.45,2], eta∈[0,.25], tau∈[-1.5,1.5], b2≤b1, |tau|≤sqrt(A0 b2). The endpoint prechecks of the earlier [high-ratio proof](Q34-High-Rank-Ratio.md) verify all necessary cuts. The arithmetic/trace/correlated Fourier–Motzkin resources of that proof are unchanged.

## 2. Three domain classes cover every candidate

- **Low ratio:** b1≤1.01, already completely excluded for E<=16h,h>a by the [low-ratio theorem](Q34-Rank-Ratio-101.md). It uses audited original and correlated exact prefixes, deterministic clipping, and a final eight-root native/hosted forest of 45,480 visits. See the full three-stage replay and receipts in that theorem; no incomplete prefix is treated as a completed certificate.
- **High ratio:** b1≥1.12, excluded by the [high-ratio direct and reverse volume theorem](Q34-High-Rank-Ratio.md). It starts from the full high ratio root, exact native and hosted replays matching 19,087 visits, 9,543 splits, zero pending.
- **Central ratio:** 1.01≤b1≤1.12, a new complete root replay described below.

The overlapping boundary values are intentional. Since these three closed classes cover every b1, a proof of the central class finishes the unrestricted q34 argument.

## 3. Additional active-lattice split-energy lower

Retain all [direct integral A and Gram](Direct-Active-Lattice-Volume.md), [reverse](Reverse-Active-Lattice-Propagation.md), and [rational reverse](Reverse-Rational-Two-Log.md) determinant bounds used for the high ratio proof. The new independent resource strengthens the first determinant lower when the corrected second transfer forces concentrated X singular energy.

Let L1=ln D1/R where D1 is the primitive active lattice determinant. On E1 the positive squared Gram spectrum of A|E1 has rank r1, total energy T R=(1−eta0)R≤R, and its first r2 squared singular eigenvalues dominate the corresponding r2 squared singular values of X by PSD addition. Let u be the fraction of X energy in its top r2 singular values, p=b2/b1, q be the fraction of energy in the top r2 Gram group of A|E1. Then q≥A0 u/T≥A0 u. For nonempty groups, the integral image volume lower and AMGM separately on the two Gram groups give

```math
 L_1\ge\frac{b_1}{2}\left[\ln(b_1/T)+
 p\ln(p/q)+(1-p)\ln((1-p)/(1-q))\right].
```

The first term is at least (b1/2)ln b1. In any outer box, corrected U2 bounds the unfiltered second transfer before the existing top-energy entropy term, so req2≤U2+b2 ln u, giving the same exact conservative u_min as in the original entropy code. Put p_max=min(1,b2_hi/b1_lo) and q_lo=(1−eta_hi)u_min. If 0<p_max<q_lo<1, the binary KL function is increasing in q and decreasing in p on p≤q; thus

```math
 L_1\ge\frac{b_1}{2}\ln b_1+
 \frac{b_1}{2}\mathrm{KL}(p_{\max}\|q_{\min}).
```

Use no extra bound if the condition fails. The code uses the outward floor of q_lo, outward ceiling of p_max, and b1 lower in both nonnegative increasing terms since b1≥1.01. This is a bound on the **actual first active-lattice determinant**, independent of the top-group KL in the raw X-volume upper; it is not another numerator entropy deduction.

It is safe to use the more recently corrected U2 within the finite refinement loop: compute d2 from the preceding valid U1 energy cap, use min(U2,rawU2−d2), derive u_min, and take max of the new split determinant with all prior d1 lower resources. Each resulting U1 is recomputed from rawU1, and old/new upper bounds combined by min. No determinant is subtracted twice. If U2<req2 the candidate is already impossible. Every ordinary and rational weighted horizon with the adapted A2 cap uses at least one reverse step, so it never uses the second-rank energy cap on the first-rank terminal determinant.

## 4. Central root exact replay

The [standalone exact source](evidence/q34-central-gap-split-gram.js) is the audited high-ratio checker with the above splitDL1 resource and root b1∈[1.01,1.12] (all other root coordinates unchanged). It starts from the entire central rectangle, not any serialized frontier. All arithmetic is fixed-point BigInt with outward floor/ceil, rigorous log/exponential tails, integer square roots, exact FM and rational envelope bounds. The closed binary split at each integer midpoint covers the parent box. Clamps remove only points violating rank order or the trace bound. Source asserts exact prechecks, forest conservation, and strict zero pending/fail, so a capped or tiny unresolved run cannot count as a proof.

```json
{"count":116779,"hist":[0,11237,16,1577,2,0,5095,0,40463,0],"left":0,"steps":58389,"cache":200000,"pending":[]}
```

There are 58,390 terminal boxes and 58,389 splits. The complete native result is in the [receipt](evidence/q34-central-gap-split-gram.log). Independent [hosted V8 receipt](evidence/q34-central-gap-hosted-receipt.json) matches every field, including count, histogram, splits, cache and empty pending. A separate replay of the normalized final assertion-bearing source also matches the native receipt. Two independent analytic/source audits verified the corrected one-step horizon endpoint, split Gram resource, compact domain, prior low-domain prefix provenance and equality reduction. The earlier segmented investigation used weaker corrected predicates up to 100,000 visits and the new split resource on its 11 pending roots, finishing at 116,781 visits; that exploratory run is not required for the proof. No numeric LP optimizer, approximate inequality decision, or unverified prefix is used in the central standalone proof.

Replay from this supplement with `node evidence/q34-central-gap-split-gram.js`. Source SHA-256 `720b3d543c772eb29cefc4967e41e53a5a5458787c1ba01e039406e484442b14`. The high and low proofs have their own explicit replay instructions and checked receipts.

## 5. Equality and rank drop

All three ratio classes exclude E<=16h,h>a at q=34. In the remaining h<=a case Schur gives E>=16a>=16h. If equality holds, a=h, every other eigenvalue is zero, and Schur equality forces normal A. Since eigenvalues are real, A=−4P for an orthogonal projection P of rank h and 4P integral. Conversely for such an A, C=4(I−P) and C²=4C; for integral z in the rational image of C, Cz=4z, so finite torsion factors are killed by 4, and h=rank P at every positive q. By the Smith equivalence of Yeo's formulation, to achieve rank drop k requires h>=k, so E>=16k, attained by A=−4 diag(I_k,0). Thus F_k=16k for every n>=k at q>=34. For the higher q equality case, the high-factor count at q=34 is at least that at q, so equality at the larger precision also implies equality in the q=34 proof.

This is one additional unrestricted precision step in the public high-order rank-drop problem, not a claim to have solved the entire problem, its sharp cutoff, or obtained peer review. The analytic and exact calculation proofs are auditable independently; end-to-end Lean verification of this new threshold is not asserted.
