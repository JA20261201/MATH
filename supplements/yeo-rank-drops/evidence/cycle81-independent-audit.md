# Independent replays and scope: the eighth quarter-grid rank drop

The target is the minimum squared error for eight rank drops when d=4. The q=32 lower bound combines (i) the previously published eighth-drop reduction, including its defective-spectrum analysis, with (ii) a four-nullity local length bound and (iii) a global five-nullity exact forest. In particular neither a matrix-realizability assumption on interval profiles nor passage from an asymptotic limit to the finite problem is needed. The verified upper witness is the diagonal error with eight entries -4, of energy 128. No all-k claim, smallest plateau threshold, priority claim, or end-to-end Lean claim follows.

## Independent local four-nullity replay

For a strong semisimple g=a=4 block assume the local finite clipped length S is at least 2R+2, where R is the reserve (squared error less 64). The prior theorem covers R≤47. In the remaining domain use the prior cofactor and Gram inequalities: w≥54, p≥34, z=w+1-p≥0, j≤30 and R≤16j−1. If w≥73 the cofactor lower bound is at least w+.161(21−w)≥64.628, contradicting its strict upper bound 63. Thus w≤72. For R≥48 the complementary rank r=R+60−w≥R−12≥36 and R≤16r. The Gram product therefore satisfies G≤16^4(R/r)^r. Instead of extremizing this bound over R, use log y≤y−1 (y>0), to obtain G≤16^4 exp(w−60). For w≥60, bound the exponential by 3^(w−60); for w<60 bound it by 2^(w−60). These intentionally loose bounds apply with no cap on the positive-integer Gram product or on its glue exponent. The clipped-length, logarithmic Gram, orbit and spectrum constraints are used with one-sided rational rounding; the program also implements a trace test, but no candidate reaches it.

* Direct per-reserve R=48,…,63: 1,959,846 glue-profile tuples considered in total, no survivors even before the last trace test.
* All R≥48: 127,576 profile tuples in the deliberately coarsened joint relaxation, no survivors before the trace test. This is a different enumeration, not a recount of the same cells.
* Independent log lower bound: split off powers of 2 and keep only the first two positive atanh-series terms for the remaining mantissa, using ln(2)>.693140. This makes each candidate easier to retain. The largest R at a given j was used only for monotone upper bounds, 48 for lower bounds; m cannot exceed the corresponding residual dimension.

The earlier three-nullity local theorem, block-triangular composition with twice the off-diagonal energy, and additivity of algebraic multiplicity yield total length ≤2E+1=255 in the s=4 branch. Eight high directions would require 256.

## Independent five-nullity replay

The final five-linear Gram forest was run from a separate file and matched its receipt byte for byte. A separately organized glue enumeration, using a 10^12 scale and explicit integer glue lower bounds, also gave 41,897 roots, 1,183 splits, 44,263 visits, 43,080 leaves and no pending boxes. The top-five Gram penalty is retained only once, and is combined with the inherited necessary conditions by logical conjunction, not by addition. The final primary proof keeps the old conditional angular cutoff at 2.5. A separate optional extension of that cutoff is not needed.

## Conclusion

The local all-reserve semisimple four-nullity one-bit bound follows with the published earlier reserve cases. In the full eighth-drop problem both remaining E=127 semisimple branches are now excluded. Since raising the precision only narrows the feasible set, the minimum 128 holds at every q≥32, for every n≥8. The audit uses established upstream mathematics and exact rational/integer finite certificates; this note is not a claim of independent peer review.
