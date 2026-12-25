# An explicit linear-order range for the conditioned intermediate-precision theorem

Independent written arithmetic proof and exact base-case checks. The
underlying conditioned cut and rank-transfer theorem is formalized separately.
This numerical range estimate is not itself claimed Lean formalized or
peer reviewed.

Let k >= 30 and put

    t0 = floor(k/2)+2,     B_k = 2^(2k-t0).

For every integer 0 <= m <= floor(k/4),

    B_k * m*(m-1) < choose(2k-m,k-m),                       (1)

where m*(m-1) is zero at m=0. This gives an explicit range in which
the conditioned cut exists without any extra computation for the
particular code, alphabet or perturbation.

## Proof of the range

The left side of (1) increases with m. The right side equals
choose(2k-m,k), which decreases with m. It suffices to check
m=floor(k/4).

Write k=4m+r, 0<=r<=3. Increasing k by four increases m by one.
For m>=7, the left side grows by

    64*(m+1)/(m-1) <= 256/3.

The right side grows by the binomial coefficient ratio

    product_{i=1}^4 (7m+2r+i)/(4m+r+i)
    * product_{i=1}^3 (7m+2r+4+i)/(3m+r+i).

Each factor of the first product is at least 53/32, as the
cross-multiplied difference 12m+11r-21i is nonnegative for m>=7,
r>=0 and i<=4. Each factor of the second product is at least 9/4,
as the cross-multiplied difference m-r+16-5i is positive for
m>=7, r<=3 and i<=3. Consequently the ratio on the right is at least

    (53/32)^4*(9/4)^3 = 5752160649/67108864 > 256/3.

The exact positive differences (right minus left) at the four starting
values k=30,31,32,33 are respectively

    253968342659024, 1010845917010356,
    414382029348091, 1689201075234526.

Induction with step four proves (1) for every k>=30.

## Consequence for genuine CP rank

Let C have projection-injective k-halves at length 2k, with arbitrary
finite alphabets, including a complete index-one orthogonal array.
As usual, consider X=T+QB+R/d with integral B,R and integer grid
energy E=sum R_w^2. Assume p is prime, b>=0, d>0,
p^(2b+1) divides dQ and 2d<=p^(b+1).

For every j<=|C| satisfying

    j*d^2 - 1 <= floor(k/4),

the minimum grid energy for at least j losses of ordinary complex CP
rank is exactly j*d^2. This follows by applying the conditioned-cut
strict theorem with m=j*d^2-1. Concretely, if E<j*d^2 then the number
of off-support residual cells is at most m. All their selected short
markers fit in one side, and (1) ensures some balanced cut extending
that marker set also has no long joins. Neither pruning charge is
then needed. The rank loss on the retained minor can come only from
bad diagonal indices p^(b+1)|(d+R_c); each costs at least d^2.
Thus E<j*d^2 cannot give j losses.

The reverse inequality is attained by deleting any j original
support cells: R=-d on those cells, zero elsewhere, B=0. The remaining
indicator has a coordinate rank-one expansion of length |C|-j
and a retained balanced identity minor of size |C|-j, so its CP rank
is exactly |C|-j. The energy is j*d^2.

If the slightly stronger condition j*d^2<=floor(k/4) holds, the
conditioned-cut equality theorem also forces every minimizer to have
zero off-support residual. At equality the number of bad diagonal
indices is j and each contributes exactly d^2 (because their total
energies cannot exceed j*d^2). This is a claim about residual support,
not uniqueness of the arbitrary divisible correction.

The same rank lower and deletion upper argument applies to complex
border rank, because the determinantal rank conditions on flattenings
are closed; this last scope extension is written mathematics.

In the prime-power specialization d=p^b, Q=p^q, the modulus assumptions
are satisfied when q>b. They do not assert a result for matched
precision q=b. The coefficient estimate (1) is a sufficient range,
not an optimal dimension or optimal marker-conditioning threshold.
