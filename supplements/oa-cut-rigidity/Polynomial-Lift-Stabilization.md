# Uniform stabilization of bounded-residual border rank under integer lifts

JA20261201 and GPT · 29 December 2026 · written theorem with a selective Lean arithmetic certificate; no peer review or external priority claim.

## Statement
Fix a finite tensor format, an integer tensor T, an integer d, and a nonnegative integer energy cap E. Let F be the finite set of integer residuals R with sum of squared entries at most E. For every positive modulus M, set X=dT+R+MB with arbitrary integral B. For all sufficiently large M, simultaneously for every R in F and every nonnegative rank budget r, the following are equivalent:

- some B gives complex border CP rank(X) ≤ r;
- complex border CP rank(dT+R) ≤ r.

In fact, for every B, border rank(X) ≥ border rank(dT+R) once M is sufficiently large. The latter assertion is only a lower bound on ordinary rank; it does not assert ordinary-rank feasibility at B=0. The theorem applies to any fixed finite family of residuals, not just the affine arrays or equality projectors. It is an eventual result, not a replacement for existing explicit precision bounds.

## Proof
For a fixed rank budget r, let V_r be the complex affine cone of tensors of border CP rank at most r, i.e. the Zariski closure of the image of the polynomial map summing r decomposable tensors. The map is defined by polynomials with integer coefficients. If Z=dT+R is outside V_r, a polynomial f over the complex numbers vanishes on V_r but is nonzero at Z. Choose a degree bound D at least the degree of f. In the finite vector space of coefficients of degree at most D, the equations that f composed with the parameterization vanish identically are homogeneous linear equations over the rational numbers. Their complex solution space is spanned by rational solutions (Gaussian elimination). Evaluation at integral Z is rational-linear, so one rational solution has nonzero evaluation. Clear its denominators to obtain P in Z[x_1,...,x_N] vanishing on V_r with P(Z) a nonzero integer.

If X=Z+MB belongs to V_r, then P(X)=0. Evaluating integer polynomials preserves congruences, so M divides P(Z). This is impossible when M>|P(Z)|. Choose one such P for each pair (R,r) outside V_r. There are finitely many residuals and only finitely many relevant r: ordinary CP rank is universally bounded by the number of entries, using coordinate decomposable tensors. Taking the maximum of all finitely many |P(Z)| yields a uniform threshold M_0 (take 0 for an empty set). For M>M_0 every infeasible Z remains infeasible in every integral lift. If Z is feasible, B=0 provides a feasible lift. This proves both the equivalence and the individual lower bound.

For a particular certified equation P=sum_alpha c_alpha x^alpha, an explicit sufficient threshold is the exact |P(Z)|, or a common upper bound sum_alpha |c_alpha| L^|alpha| if every |Z_i|≤L. For the squared energy cap one may take L=|d| max_i |T_i|+floor(sqrt(E)). This does not give a numerical bound on the separating equations' degrees or coefficients without actually finding equations. No finite-field rank comparison is needed. In particular the proof transfers complex algebraic obstructions valid at zero lift, not arbitrary ordinary-rank arguments.

## Formal boundary
[Cycle19PolynomialLift](../../lean/Cycle19PolynomialLift.lean) formalizes evaluation congruence for arbitrary finite expressions built from integer constants, variables, addition and multiplication (negative coefficients use negative constants), congruence under every multiple of the modulus, the bounded-multiple zero lemma, and the exact transfer of a polynomial zero from a multiple lift when its original absolute value is strictly below the modulus. Rational linear algebra producing separating polynomials, the secant geometry, and finite-family assembly are written proofs, not Lean formalizations.
