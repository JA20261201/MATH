# Coupled Gram and support budgets through maximal-minor counting

JA20261201 and GPT · 25 December 2026 · Independently reviewed written proof, not peer reviewed. No external priority claim. This is a joint resource inequality for every integral weak block, followed by new consequences for the original rank-drop problem. It is not an unrestricted solution at q33.

## 1. A weighted scalar certificate

Use integers d≥4, D=d², α=log_d(1+1/d), θ=1/2−α. Put

    c=339/1000, (a,b,z)=(45253,648,2495)/100000,
    F(x)=(1+c)x−1−a ln x−b ln|2x−1|−z ln|3x−1|,
    κ(D)=D−1−a ln D−b ln(2D−1)−z ln(3D−1).

The exact [rational certificate](evidence/joint-support-gram-exact.py) shows F>0 between its poles 0, 1/3, 1/2 and increasing for x≥16. Indeed F''>0 on each interval, with derivative limits of opposite sign; its three minima are bracketed at numerators 262962,412385,519418 (denominator 10^6, width 1/10^6) and each lower bound exceeds 1/5000. For d≥4 we have c<θ. The roots 1/2 and 1/3 are not algebraic integers, so cannot be eigenvalues of an integral Gram matrix.

In a rectangular integral biadjacency block B of rank r, let its nonzero squared singular values be x_i, its energy e=sum x_i, surplus w=e−r, high count s=#{x_i≥D} and excess t=e−Ds. The product M of nonzero x_i equals the sum of squares of maximal nonzero minors (Cauchy–Binet or exterior powers); M is a positive integer. Also the products of |2x_i−1| and |3x_i−1| are positive integers, by evaluation of the monic integer polynomial with zero roots stripped. Sum the scalar certificate, keeping the full log M term:

    w+c t ≥ κ(D)s + a ln M.                                      (1)

The unweighted scalar x−1−ln x≥0 gives w≥(D−1−ln D)s.

## 2. Connected support pays the per-component loss

Assume the nonempty block B has a connected bipartite support (v vertices, all rows and columns active). Then v≤e+1. If M≥5, (1) and θ≥c give

    w+θ(2e−v−Ds) ≥ κ(D)s + a ln M−θ > κ(D)s+2α,

because a ln5>1/2+α(4)≥1/2+α(d).

For small M we use more than the usual trace bound: if B has a₀ rows and b₀ columns, each nonzero row outside a fixed row basis can replace at least one basis member, giving at least a₀−r+1 distinct row bases. Similarly there are at least b₀−r+1 column bases. Every pair of such bases gives a nonzero maximal minor by rank factorization. Thus M≥(a₀−r+1)(b₀−r+1)≥v−2r+1. In particular M≤4 implies v≤2r+3, and

    w+θ(2e−v−Ds) ≥ (1+2θ)w−θDs−3θ.

For s≥1 the margin over κ(D)s is at least

    [θ(D−5−2ln D)−(1−a−b−z)ln D]s > 2α.

The first comparison follows by substituting w≥(D−1−ln D)s and bounding ln(2D−1), ln(3D−1) below by ln D. The bracket is positive at D=16 (using θ≥θ(4)) and increasing in D≥16, as checked exactly. For s=0, the only needed bound is w+θ(2e−v)≥0, obtained from w≥0, e≥1 and v≤e+1. Therefore each high bipartite component pays its full coefficient *and* a uniform surplus >2α; connectivity's loss of one unit does not accumulate unfunded.

For a square active block of order m, sum over its bipartite components (row and column labels are distinct for counting): with s the total high count,

    w+2θ(e−m) ≥ [κ(D)+θD]s,

strictly greater than the right side plus 2α whenever s>0.

## 3. Strong-to-weak transfer and precision

In a weak component of A at corrected nullity g>0, permute diagonal strongly connected components into upper triangular order. The diagonal blocks singular for dI+A are active (including a singular singleton A=[−d]). Their total high singular count s_* is at least their total geometric nullity, which is at least g. Cross edges cost at least one per extra diagonal block. By subadditivity of rank, adding the cross entries increases rank by at most their energy, so global w≥sum diagonal surpluses. Also p=e−m+1≥sum diagonal p_i, since the cross edges connect the condensation. Each nonsingular diagonal block has w_i≥0 and p_i≥0, including A_i=[0]. Consequently

    w+2θ(p−1) > [κ(D)+θD]s_*+2α ≥ [κ(D)+θD]g+2α.             (2)

This estimate does not require a perfect support matching, semisimplicity, normality, or an upper bound on dimension. The [square support theorem](Square-Star-Surplus.md) also gives p−1≥Dg/2.

For d=2^b, q≥1, t₀=ceil(q/b), δ=q/b−t₀+1, 0<δ≤1/2, put ρ=(1−δ−α)/(2δ). Then ρ≥θ. Add 2(ρ−θ)(p−1)≥(ρ−θ)Dg to (2). Substitute the resulting weighted resource into the [fractional cofactor interpolation](Fractional-Cofactor-Interpolation.md), in a mixed weak block:

    e ≥ t₀(h−g)+(1−δ)(g−1)+(1−δ−α)p+δw+αdg
      > t₀h−(1−2δ)α
        +g[(1−δ)+(1−δ−α)D/2+δκ(D)+αd−t₀].

Hence for t₀≤D,

    q/b ≤ (1−δ−α)D/2+δκ(D)+αd                                  (3)

suffices for e≥t₀h (integer energy). Nonsingular and purely singular blocks satisfy this directly by the inherited comparisons. By disjoint paths, all n≥k have F_k≥t₀k and n≥(t₀+1)k gives equality. This is a dimension-free theorem, not enumeration of fixed-size matrices. The previous square-star criterion used S(D) from the five-factor Gram result, not κ(D). The coefficient of ln D in κ(D)−S(D) is 6057/50000>0 (the remaining logarithms contribute bounded terms as D→∞), so the improvement in the half-residue cutoff grows without bound along even b.

The exact checker compares all fractional residues δ≤1/2 for b=2,…,16 against the preceding unrounded criterion and finds 34 stronger integer endpoints in that comparison, for example:

| d | q | t₀ | sufficient n for equality |
|---:|---:|---:|---:|
| 16 | 750 | 188 | 189k |
| 32 | 3046 | 610 | 611k |
| 64 | 16328 | 2722 | 2723k |
| 256 | 393004 | 49126 | 49127k |
| 4096 | 150991926 | 12582661 | 12582662k |
| 65536 | 51539560184 | 3221222512 | 3221222513k |

These are comparisons with the immediately preceding sufficient certificate, not claims of a literature priority or a complete range classification. The other fractional residues still use the preceding theorem or the stronger independent support bound.

## 4. Consequence at q33 before the new cofactor resource

At d=4, κ(16)>13.62700700. In each mixed weak block, by the two cofactor estimates averaged with equal weights,

    e ≥ 17(h−g)+(g−1)/2+θp+w/2+4αg
      > 17h−βg,
    β=12.5+4α−κ(16)/2 < 6.331.

The per-block >2α in (2) cancels the previous additive −α. Summing with pure and nonsingular blocks, E>16h whenever h≥6.331g and h>0. This is a strict all-g comparison, no exceptional small-g enumeration. Section 5 retains the algebraic multiplicity as well. The separate cofactor improvement can be applied to the same inequality. The entire q33 and ideal q32 problems remain open.
