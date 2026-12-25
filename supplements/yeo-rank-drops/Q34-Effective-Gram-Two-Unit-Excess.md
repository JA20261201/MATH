# q34 saturation for effective Gram deficit at most two and unit rank surplus

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

This is a dimension-free extension of the [effective deficit-one theorem](Q34-Effective-Gram-One-Saturation.md). We prove saturation in the stated class m<=2 and r1-R<=1. It is not the full deficit-two class or unrestricted q34. The proof is independently reviewed and the final two residual forests have been replayed with exact arithmetic.

## 1. Gram-root reduction

Use the notation of the deficit-one theorem: d=4, C=4I+A, h counts Smith factors divisible by 2^36 including zeros, s=dim ker C, a is the algebraic multiplicity of -4, R=||A||²-16s, r1=rank X, u counts exact Gram roots 16, m=max(s-u,0). The goal is ||A||²>=16h. If m<=1 the earlier theorem applies; if r1<=R the [rank-bounded theorem](Q34-Rank-Bounded-Subclass.md) applies. Otherwise under the stated class we have m=2 and D=r1-R=1.

As in the deficit-one proof, remove the u=s-2 exact roots 16 and the zero roots from the monic integral Gram polynomial. The remaining positive roots have trace minus degree W'=15m-D=29. The same product bound on the top a'=m+a-s roots and the two-log nonnegative function G imply W'>13a'. Consequently a'=2, a=s. At least two residual roots are at least 16 by minmax; three would have total G cost >39, impossible. Therefore exactly two remain at least 16. Their sum of excesses over 16 is less than 60/19, because G(16)>13 and G'(x)>19/20 for x>=16 (the exact same estimates and prechecks as in the deficit-one proof). The top s full Gram roots are these two and s-2 exact 16 roots. Ky Fan applied to K as before gives

```math
 \|U\|^2\le 60/19,\qquad \eta\le 60/(19R).
```

Neither this proof nor the domain reduction restricts the rank of U itself.

## 2. Residual domain and exact validation

Since D=1, R>=100 is covered directly by the published b1<=1.01 theorem. For R<100 suppose E<16h. The earlier q35 interpolation forces R>512H/33 where H=h-s, and integrality gives R<=16H-1. The same six tuples follow: (H,R,r1)=(3,47,48),(4,63,64),(5,78,79),(5,79,80),(6,94,95),(6,95,96). The first four reuse exactly the g=0 normalized domains detailed in the deficit-one theorem, because eta<=60/(19R)<1/5. No restriction on matrix dimension or separate s enters those predicates.

The remaining two use the [standalone exact source](evidence/q34-m2-D1-H6-final.js), which differs from the deficit-one H6 certificate only in the widened eta cap, associated precheck, comments and expected receipts. All rank, integer trace and normalized constraints are unchanged.

| R | H | Initial roots | Visits | Splits | Unresolved |
|---:|---:|---:|---:|---:|---:|
| 94 | 6 | 7828 | 7828 | 0 | 0 |
| 95 | 6 | 8059 | 8637 | 289 | 0 |

Both exact BigInt replays (native Node and independent hosted V8) match all proof-bearing counts and histograms; visits=roots+2*splits and terminal counts=roots+splits. See [native receipt](evidence/q34-m2-D1-H6-final.log). Source SHA-256 `98e362ac6abb5dd75708af95838583c42b151eaaf52dc03a8f0326ecd2c4fbc3`. Replay with `node evidence/q34-m2-D1-H6-final.js`.

Together all cases prove E>=16h for m<=2 and r1-R<=1 at q>=34, with extension to larger precision by monotonicity. Cases m=2 with larger rank surplus remain outside this theorem; general q34 remains open. No new Lean claim.
