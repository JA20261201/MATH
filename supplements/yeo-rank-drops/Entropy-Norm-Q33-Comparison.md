# Joint projection entropy and norm transfer: a four-to-five regime for q33

JA20261201 and GPT · 25 December 2026 · Independently reviewed written proof with exact scalar checks; not peer reviewed. No priority claim.

For any integral matrix A in the original d=4,q=33 problem, write E for its squared Frobenius norm, g for geometric nullity of C=4I+A, a for the algebraic multiplicity of −4 in A, and h for the number of Smith factors of C divisible by 2^35, including its zero factors. In every dimension, with no conditions on normality, nullspace overlap, multiplicity or orbit degree,

**if h≥4.914g and h>0, then E>16h.**

This is a substantial strengthening of the previous unconditional six-to-seven-to-one resource comparisons, but leaves the unrestricted q33 and ideal q32 cases open. It rules out a range of any putative extremizer; it is not a proof of the existence or nonexistence of such an extremizer at smaller h/g.

## Combine genuinely independent inequalities

The [projection entropy proof](Projection-Entropy.md) using the [residual-component normalized cofactor bound](Residual-Component-Cofactor.md) gives, with α=ln(5/4)/ln 4 and L=1987/200=9.935,

    E ≥ 17h − (16.5−5α−L)g + L(a−g)
      = 17h − (16.5−5α)g + La.                              (1)

On a mixed weak component it even provides an extra +α, which we discard for this global inequality. On a nonsingular corrected weak block use the inherited nonsingular bound 17h. On a pure block h=g, use Schur's Frobenius inequality e≥16a, valid even at defective −4, which dominates the right-hand side of (1). Sum over weak blocks; Smith high counts, energy and both multiplicities add.

Independently the [norm-aware angular transfer](Norm-Orbit-Transfer.md) combines a two-sided finite-group inequality with integral Gram eigenvalue log-majorization, giving

    E ≥ 16.5h − (15.5−S(16))a > 16.5h − B a               (2)

when a>0, and non-strictly when a=0. Here S(16)>13.23645 is the previous five-factor Gram value, and B=45271/20000=2.26355. No hypothesis on the size or Mahler measure of the irreducible factors is required in (2): its proof budgets the sum of all factor valuations against the 2-adic norm in the same quotient. Thus (1) and (2) apply to the same original matrix, without adding two lower bounds as if they were disjoint energy sources.

Take a convex combination with weight B/(B+L) on (1) and L/(B+L) on (2); the algebraic multiplicity cancels exactly. Then

    E ≥ [16.5+B/(2(B+L))]h − [B(16.5−5α)/(B+L)]g.

The coefficient of h exceeds 16. The sufficient ratio on h/g is

    2B(16.5−5α)/(L+2B) < 4.914,

by an exact rational lower enclosure on α. For g=0 and h>0 the nonsingular bound already gives strictness. For g>0, the strict numerical separation suffices even ignoring any extra positive constants. This proves the claimed criterion for arbitrary sums of weak components without requiring individual ratios to agree.

A useful independent necessary condition for a putative E≤16h example follows from (1): h≤(16.5−5α−L)g−L(a−g). In particular the algebraic multiplicity is close to geometric one, a/g <1.48 when g>0 and h≥g. When a=g, (2) by itself gives the sharper sufficient ratio h≥4.5271g.

The new theorem pushes the original problem in the direction of the general case rather than merely resolving another finite-size enumeration. It is an ordinary mathematical derivation using independently assessed dependencies. The [exact checker](evidence/entropy-norm-combined-exact.py) verifies the constants and implications; the graph, spectral, Smith and analytic arguments are not claimed as end-to-end Lean theorems.

**Later result.** The [single joint support–orbit budget](Joint-Support-Orbit-Q33.md) and stronger [forest cofactor](Forest-Low-Block-Repayment.md) reduce the unrestricted ratio to 3.965. This earlier independent comparison remains valid.
