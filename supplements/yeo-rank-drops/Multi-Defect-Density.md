# How many independent defective chains can a q32 counterexample carry?

JA20261201 and GPT. Written proof with an elementary rational certificate. Not peer reviewed; not an end-to-end Lean proof.

**Theorem.** In the matched quarter-grid matrix problem, put C=A+4I, s=dim ker C, E=||A||_F², and R=E−16s. Let h count Smith factors of C divisible by 2^(q+2), including zeros, H=h−s, and let ℓ count the Jordan chains at eigenvalue −4 of A having length at least two. In every proposed ideal-bound violation E<16h at any q≥32,

    R>64ℓ,   H≥4ℓ+1.

This controls the *number* of defective chains in every dimension and at all multiplicities. It does not bound the length of an individual chain or assert that a counterexample exists. The previous single-chain bound H≥6 remains stronger for ℓ=1. Here, for example, H≤8 forces at most one chain of length at least two, and H≤12 permits at most two.

**The block flag.** Use the true-kernel orthogonal splitting A=[−4I,U;0,X] of the [directional first transfer](Directional-Defective-Any-Nullity.md), r=rank X, W=im X. In the quotient by the full eigenspace each −4 Jordan chain loses its first vector. Hence Z=ker(X+4I) has dimension ℓ, lies in W, and X|Z=−4I. Set B=[U;X], Y=[U;4I+X] and T=AᵀY. The previously proved first transfer gives vol_r(TX)≥2^(32H) using q32 and the fact that the q32 high count is at least h. The case ℓ=0 follows from H≥3 and R>15H in the [ideal deficit reduction](Ideal-Two-Finite-Drops.md); assume ℓ>0. We will derive a contradiction if R≤64ℓ. Normalize

    b=R/ℓ,   t=r/ℓ−1,   D=b−16,   u=||U||²_F/ℓ,   v=||U|Z||²_F/ℓ.

Since ||X|Z||²=16ℓ, D≥u≥v≥0. If D=0 then U=0 and TZ=0, contrary to the transfer. For 0<D≤48, the unfiltered bound for the rank-r volume is [(4+√(R/r))R/r]^r. If y=R/r≥2, then (4+√y)²y²≤16y³<16^y: at y=2 this is strict and 3/y<ln16 thereafter. Hence vol_r(TX)²<2^(4R), already impossible since E<16h gives 4R<64H. We may take y<2; thus t>b/2−1≥7 and D<16t.

On Z, T|Z=[−4I;Uᵀ] U|Z. By the exterior product inequality and AM–GM, its squared ℓ-volume is ≤[v(16+u)]^ℓ: the largest ℓ eigenvalues of 16I+UUᵀ have sum ≤16ℓ+||U||²_F. If rank U|Z<ℓ the whole transfer vanishes instead. On W'=W∩Z^⊥, use the exact identity T=4[−U;Xᵀ]+[0;BᵀB]. Removing the Z columns leaves squared Frobenius budgets at most ℓ(D−v) for both [−U;Xᵀ]|W' and B|W': the omitted X columns cost 16ℓ, and the Xᵀ columns cost at least 16ℓ by projection back to Z. Nuclear triangle, Cauchy–Schwarz on r−ℓ singular values and ||Bᵀ B|W'||_*≤||B||_F||B|W'||_F imply a mean singular-value upper a√(1−v/D), with a=4√(D/t)+√(bD)/t. Restriction then Hadamard bounds the full squared r-volume of T on W by the product of these two block estimates. The top ℓ singular squares of X are each ≥16 by min–max on Z. Since the total average of the nonzero singular squares is at most R/r<2, AM–GM with the top ℓ constrained yields vol_r(X)² ≤ [16((D−u)/t)^t]^ℓ: product for fixed trace is maximized when the exceptional squares are all exactly 16 and the rest equal. Multiplying gives

    vol_r(TX)^(2/ℓ) ≤ 16 (D/t)^t a^(2t) v(16+u)(1−v/D)^t(1−u/D)^t.

In the factor involving u, (16+u)(1−u/D)^t decreases on [0,D] because D<16t; replace u by v. Put x=D/t. For j=1,2, (v/D)^j(1−v/D)^(2t)≤(j/(2te))^j, using 1−z≤exp(−z) and maximizing z^j exp(−2tz). These two estimates give the useful bound

    vol_r(TX)^(2/ℓ) ≤ 16(8x/e+x²/e²) · [x(4+√((b/D)x))]^(2t).     (1)

All source dimensions in the flag are integers; the normalized t need not be an integer. No mesh over t or over the two shared Frobenius budgets is used.

**Uniform scalar comparison.** For 16<b≤64 and t>b/2−1, x<48/31 (use monotonicity of (b−16)/(b/2−1)). The prefactor in (1) is <2^(13/2) from e>27/10, by squaring a rational comparison. On 16<b≤24 we may first enlarge (1) by replacing D by 8 and b by 24 at fixed t: each factor increases when expressed as x=D/t, √(b/t), and t is positive. The enlarged x<8/7<48/31. In this first interval write D'=8, c=3. In subsequent intervals set D'=D, c equal to the tabulated upper bound for b/D. In either case the log₂ of the last factor in (1) is at most D'·G(c), where

    G(c)=sup_{x>0} [2 ln(x(4+√(cx))) / (x ln 2)].

For any positive p, the tangent bounds for square root and log give
ln(4+√(cx))≤ln(4+p)−p/[2(4+p)]+cx/[2p(4+p)]. Maximizing (ln x+A)/x gives exp(A−1). Consequently

    G(c) ≤ (2/ln2) [ c/(2p(4+p)) + (4+p) exp(−1−p/(2(4+p))) ].

| b interval | c | p | strict upper G(c) |
|---|---:|---:|---:|
| (16,24], (24,48] | 3 | 27/20 | 5.606 |
| (48,60] | 3/2 | 19/20 | 5.235 |
| (60,64] | 15/11 | 91/100 | 5.192 |

The bounds use only ln2>6931/10000 and a 14th-degree lower Taylor sum for exp at a positive rational argument. In the first interval 13/2+8·5.606<64≤4b. In each other interval the affine upper 13/2+G_upper(b−16) has slope >4 and is strictly below 4b at the right endpoint; this proves it throughout. Thus (1) is strictly less than 2^(4b) and vol_r(TX)²<2^(4R), contradicting its required squared volume. This proves R>64ℓ and H>4ℓ by R<16H.

[Exact rational scalar certificate](evidence/multi-defect-density.py) · [receipt](evidence/multi-defect-density.log).

Independent review of the normalized exterior argument confirmed the Jordan quotient, column restrictions, AM–GM and scalar tangent. [Independent alternating-Taylor rational check](evidence/multi-defect-density-independent.py) · [receipt](evidence/multi-defect-density-independent.log).
