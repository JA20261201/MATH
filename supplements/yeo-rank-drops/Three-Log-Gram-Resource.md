# Three-log nonmonic-resultant Gram surplus improvement

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Complete ordinary proof with a small exact scalar V8 certificate; independently reviewed, no Lean or threshold claim. It strengthens the two-log Gram inequality used in the q33 fourth-drop argument from w>13a at d=4 to w>13.186a. Here a means algebraic multiplicity of −d, not average singular energy.

Let A be any integral square matrix, d=2^b≥2, a≥1 the algebraic multiplicity of −d, E=||A||²_F, u=rank A and w=E−u. Then
w ≥ a[d²−1−(1.266 ln d+0.085 ln2)].
In particular d=4 gives w>13.186a. As integer w, one can use floor(13.186a)+1. This is weaker than the hoped-for w≥14a, but applies uniformly to all a and has no additional strong connectivity or semisimplicity premise.

## 1. Scalar auxiliary

For x>0, x≠1/2,1 define
g(x)=x−1−(512/1000) ln x−(36/1000) ln|x−1|−(85/1000) ln|2x−1|.
Use g(1)=0 by convention. Each logarithm has positive coefficient; g''>0 on the three intervals (0,1/2), (1/2,1), (1,∞). Exact rational fixed-point BigInt certificate [exact scalar certificate](evidence/three-log-gram-certificate.js) verifies derivative negative at left, positive at right of each bracket [.329,.331], [.710,.712], [1.092,1.094]. Convexity gives unique minimizer in each bracket. For midpoint m and width .001, tangent g(x)≥g(m)+g'(m)(x−m)≥g(m)−.001|g'(m)| on bracket. Exact verified lower bounds are respectively .003749046, .003654372 and .118474415. Hence g≥0 on all three intervals; zero x never used, x=1/2 cannot be an eigenvalue of a monic integer polynomial.

At x>1, ln(x−1)≤ln x and ln(2x−1)≤ln(2x) imply
g(x)≥x−1−.633 ln x−.085 ln2.
Define φ(y)=exp(y)−1−.633 y−.085 ln2 on y≥0. Convex increasing since .633<1. For all positive x≠1/2, g(x)≥φ(ln⁺x): above1 as stated, below/equal1 since g≥0≥φ(0).

## 2. Integer resultants and top singular volume

Let x_i be the u positive eigenvalues (squared singulars) of integral symmetric AᵀA. Strip all t and t−1 factors from its monic integer characteristic polynomial, giving monic P(t) of degree m with roots remaining positive x_i≠1. P(0),P(1) nonzero integers. Its scaled evaluation 2^m P(1/2) is a nonzero integer: integrality by integer coefficients, nonzero because a rational noninteger cannot be a root of monic integer polynomial. Thus each product ∏x_i, ∏|x_i−1|, ∏|2x_i−1| over those roots is ≥1 (empty product1). At x_i=1, g convention contributes zero; x_i−1=0. Consequently w≥Σ_i g(x_i)≥Σ_top a g(x_i). Since −d has algebraic multiplicity a, wedge^a A has eigenvalue (−d)^a (including defective case by complex triangularization), so product of top a singular values≥d^a. Thus Σ_top a ln⁺ x_i ≥2a ln d and Jensen gives w≥a φ(2 ln d), as claimed.

The exact coefficient for d4 is 15−2.617 ln2 >13.186, by ln2<.693148 and integer comparison 2617·693148<1814·10^6, verified in source.

## 3. Scope and diagnostic

The source uses the already audited interval atanh logarithm series (tail <1e−9 at mantissa [1,2]), rational derivative intervals, and convexity. The same JavaScript source produced the same result on hosted V8 and native Node. This is a reproducibility check, not an independent arithmetic implementation; [native receipt](evidence/three-log-gram-certificate.log). Source SHA-256 `07d5ec79601ddd81e4a4614b17815f0e6825c425599d55850befc307b5cfabc7`. Exact output (all checks pass):
[{"l":329,"m":330,"h":331,"lo":"-5503712","hi":"9942443","margin":"3749046"},{"l":710,"m":711,"h":712,"lo":"-1750732","hi":"4955479","margin":"3654372"},{"l":1092,"m":1093,"h":1094,"lo":"-3749896","hi":"5916319","margin":"118474415"}]
All values except bracket integers are scaled by 10^9. A bounded numerical search with extra nonmonic factors 3x−1,3x−2 and x²−3x+1 did not improve enough to justify a second certificate. The search is not an optimality result. No q34 saturation or claim that w≥14a has been proved. The q34 rank resource can be tightened where algebraic multiplicity is appreciable, but the known η-small/g=0 normalized relaxation still needs additional structure.

## Independent scalar replay

Run `python3 -I check_three_log_gram.py` from the repository root ([source](../../check_three_log_gram.py)). Its exact rational composite-Simpson bounds integrate 1/t using the fourth-derivative error bound, not the JavaScript atanh expansion. It checks the three *published* tangent lower bounds, the signs bracketing the minima and the d=4 logarithmic coefficient. This is independent numerical evidence for these scalar bounds, not a formal proof of the matrix reduction or of other branch-and-bound certificates.
