# Rank-one positional lifts for arbitrarily fine grids

JA20261201 and GPT · Elementary baseline, not peer reviewed.

**Scope.** This is a simple positional-encoding construction for the weak congruence regime of the simultaneous two-error model. It gives an actual integral grid lift with one ordinary CP term, not a numerical rank bound. It makes no priority claim about positional encoding, does not solve the matched-precision regime, and uses unrestricted divisible corrections (no bound on their norm or heights).

Let the finite coordinate alphabets have sizes n_1,...,n_l all positive, and put N=product n_i. Enumerate symbols in each alphabet as the integers 0,...,n_i-1. For a coordinate word w define the mixed-radix exponent

```math
m(w)=\sum_{i=1}^{\ell} w_i\prod_{j<i} n_j.
```

This is a bijection from the words onto 0,...,N-1. Let T be any integer tensor on these words, let Q be an integer with |Q|>=2, choose an integer r>=2 divisible by Q, and choose a positive integer grid denominator d divisible by r^{N-1}. Define

```math
\lambda=\sum_v T(v) r^{-m(v)},\qquad
A(w)=\lambda r^{m(w)}.
```

This is a genuine rank-at-most-one rational CP tensor: each mode has coordinate vector with entry r^{a product_{j<i} n_j}; absorb lambda into one factor. The scalar and all entries are rational, and dA is integral. Split the sum defining A by the relative exponents. Since m is a bijection,

```math
A(w)=T(w)+QB(w)+R(w)/d
```

with actual integer tensors

```math
B(w)=\sum_{m(v)<m(w)} T(v) r^{m(w)-m(v)}/Q,\qquad
R(w)=d\sum_{m(v)>m(w)}T(v) r^{-(m(v)-m(w))}.
```

The first sum is integral because every positive power of r is divisible by Q. The second is integral because its maximum exponent denominator divides r^{N-1}, which divides d. This verifies the original grid and correction equations on every cell.

If M=max_w |T(w)|, then |R(w)|/d <= M sum_{j=1}^{N-1} r^{-j} < M/(r-1) for N>1 and M>0 (zero-length sums pose no difficulty). In particular,

```math
E=\sum_w R(w)^2 < d^2 N M^2/(r-1)^2.
```

One can strengthen the bound using the Euclidean triangle inequality on the shifted coefficient vectors. Identify the tensor with the N coefficients in increasing mixed-radix order. The normalized residual vector equals the sum of the shifted input vectors multiplied by r^{-j}, j=1,...,N-1; each shift is norm-nonincreasing after truncating and padding by zeros. Therefore

```math
\|R\|_F/d\le \|T\|_F \sum_{j=1}^{N-1} r^{-j} < \|T\|_F/(r-1)
```

for nonzero T. This argument gives the sharper universal bound E<d²||T||_F²/(r−1)², not just a coordinatewise estimate.

## Exact minimum CP rank in the fixed-congruence / fine-grid regime

Suppose T is any nonempty 0-1 indicator tensor, in particular a full or partial orthogonal-array indicator of any order. Write C for its support. Take r>=2 with Q|r and r-1>=sqrt(|C|), and d divisible by r^{N-1}. The construction yields E<d². Rank zero is impossible under the same budget: if A=0, every support coordinate has R(w)/d=-1-QB(w), a nonzero integer since |Q|>=2, costing at least d² per support coordinate. Hence the minimum ordinary complex CP rank at energy budget E<d² is **exactly one**, not merely at most one. The same conclusion holds over the rationals/reals and for complex border rank (the only rank-zero tensor is zero). There is no restriction on C's distance; a full OA can start at rank |C|.

For Q=p^q with p prime and q>=1 fixed, let d=p^b and r=p^a, where a=floor(b/(N−1)) for N>=2. Once a>=q and r>=2, all hypotheses on divisibility hold and r grows without bound as b increases. The prime-power condition p^{v_p(dQ)}>=2d is automatic. The normalized Frobenius error bound tends to zero, with rate O_{N,T,p}(d^{-1/(N−1)}). Thus even maximal-distance code indicators can lose nearly their entire ordinary rank in this weak congruence / arbitrarily fine-grid regime. This does not contradict the many-cut theorem, whose deletion-optimal sufficient condition requires the visibility coefficient to be <=1/d²; as d grows for fixed N, that condition can fail. Nor does the present result imply anything about high precision q>2b: this construction requires b>=(N−1)q.

For N=1 the tensor already has rank at most one and B=R=0 suffices.

## Efficient two-word variant

For two distinct codewords u,v in a projection-injective length-2k code, let D be their Hamming distance. No third codeword belongs to their mixed binary cube: any mixed word agrees with u or v on at least k of the 2k sites, which determines the codeword. Choose r divisible by Q and d divisible by r^D. On the cube define S(w)=(d+d/r^D) r^m, where m is the number of v-symbols chosen among the D differing coordinates. Extend S by zero off the cube. This is an integral rank-one tensor, explicitly the scalar times a product of coordinate vectors with coefficients 1 and r on the two varying symbols and coefficient 1 at each fixed symbol. Set A=T-e_u-e_v+S/d. This has a decomposition into |C|-1 terms and dA integral.

On weight m=0,...,D-1 put R_m=d/r^{D-m}; on the other endpoint m=D put R_D=0. Off the cube set R=0. For m=0 the difference S-d from the scaled endpoint target is R_0; for 1<=m<D, S-R_m=d r^m; at m=D, S-d=d r^D. All differences left after removing the target and residual are multiples of dQ. Consequently

```math
E/d^2=\sum_{m=0}^{D-1}\binom{D}{m} r^{-2(D-m)}
=(1+r^{-2})^D-1.
```

If r²>=2D then this is strictly below one, since binom(D,j)<=D^j and the finite geometric sum from j=1 to D at ratio D/r² is less than one. It is sharper in grid-denominator requirement than the full positional encoding (r^D instead of r^{N-1}). For fixed Q=p^q and d=p^b, taking r=p^{floor(b/D)} once floor(b/D)>=q shows normalized error tending to zero at O_{D,p}(d^{-1/D}). This is an explicit all-order rank-saving mechanism in any such code with at least two words. The low-grid variant [TwoWord-Rank-Saving](TwoWord-Rank-Saving.md) further obtains rank at most eight at d=8, Q=2, E=40 for the ternary order-four full OA.

For any j disjoint pairs of codewords, apply the local construction to each pair with a common d divisible by r^{2k}. Cubes need not be disjoint, as the integral corrections and residuals add. The resulting CP decomposition has at most |C|-j terms. By the Euclidean triangle inequality, the total grid energy is at most j²d²((1+r^{-2})^{2k}-1), which gives a smaller grid requirement than the universal one-term construction for low-order rank losses.

All expressions are exact algebraic identities. The companion script replays every entry and the explicit family of rank-one factors in a complete OA and a signed integer tensor. It is supplementary computational evidence, not a Lean formalization or a claim of new mathematics.

## Prior-work comparison
OpenAI's [*Arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), Section 6, Theorem 6.1 (p. 19 discussion; the example $`A_{ij}=L^{i-j}`$), already illustrates that large fractional-denominator allowances permit rank-one geometric approximations of identity matrices with a large divisible error. This note uses the same elementary positive-power/negative-power phenomenon, extending it here by positional labels and explicit local cube replacements. The paper's principal theorem treats the opposite asymptotic regime of denominator bits small relative to congruence bits, with relative norm control.

For a sharper and genuinely domain-specific fixed-modulus comparison, Tong Zhang's [*Arithmetic Approximation of Addition Tensors at Prescribed CP Rank*](https://world.stonezhang.com/papers/RankBudgets.pdf), Theorem C, derives the optimal denominator-growth exponent for cyclic addition tensors at every prescribed rank below the group order under a fixed modulus. The present positional construction is only a generic sufficient grid size; it cannot replace those sharper exponents, and neither it nor the two-word witnesses should be claimed as the first discovery of fixed-modulus rank saving. The small OLS3 grid witness and uniform full/partial OA cube-replacement calculations are the specific finite examples certified here.

For the zero tensor the construction produces zero; the rank-one conclusion applies to nonempty indicator supports. The fixed-modulus positional construction and its general pair version are written proofs with exact executable checks, not additional Lean results.

[Exact verification script](new-evidence/verify-positional.py) ([receipt](new-evidence/positional-check.log)).
