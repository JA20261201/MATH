# Coupled Gram–angular facets for the quarter-shift

JA20261201 and GPT · Written mathematics and exact scalar checks. The inequalities below are independent necessary conditions, not to be added. No assertion of a new exact rank-drop value follows without a verified transfer or a separate argument.

In the semisimple orthogonal splitting of the integral matrix A at eigenvalue −4, let s denote its multiplicity and X the residual block. Put W=‖U‖², w=‖A‖²−rank A, P=the product of the positive roots of the Gram spectrum, and let m, α, V be the degree, constant-term valuation, and valuation at −4 of the even-constant nonzero residual factor. As usual the coefficient on m is positive, so one may instead use the degree of the full nonzero residual factor.

For each row put B=w−sF−a ln P. Then B ≥ 2c (ln 2) α + k₁W, and

    V ≤ 2.074 m + 2B − (1.16+4δ) (ln 2) α − 2k₂W.

| weights, in millionths, on x, x−1, 2x−1 (unless marked) | F | a | c | δ | k₁ | k₂ |
|---|---:|---:|---:|---:|---:|---:|
| 680000,60000,0 |12.95215|.68|.655|.115|.91256|.89412|
| existing five-linear middle auxiliary |13.144298219|.579930|.604|.064|.92095|.90251|
|562000,69020,31720|13.14596943|.562|.730|.190|.912602|.894164|
|595000,95850,8020|13.06320252|.595|.769|.175|.907842|.892780|
|582000,84920,16330|13.10030872|.582|.742|.201|.910535|.892160|
|721000,38160,0|12.89762433|.721|.569|.029|.916831|.898393|

**Scalar proof.** Write f(x)=x−1−Σᵢaᵢln|pᵢ(x)| and set f(1)=0. The standard resultant product gives w≥a ln P+Σf(μ) over positive Gram roots. The only possible positive integral algebraic root among the listed linear factors is 1; divide the Gram characteristic polynomial by all powers of t and t−1 before taking resultants. Define u(x)=ln⁺x, φ(u)=max(.54u,.835u+1.595−1−1.595 ln1.595) as in Exterior-Orbit-Charge. Our exact certificates give
f(x)≥max{cu(x),φ(u(x))+δu(x)}. On x<1 the right side is zero. On each interval cut out by the linear roots, f'' is positive; on x>1 the difference between f and either relevant log-affine branch is likewise strictly convex. Its unique stationary point is bracketed by the rational derivative. In each bracket, its left endpoint gives a lower bound for x−1, and the maximum of the two endpoint absolute values gives an upper bound for every convex absolute linear factor. Logs are enclosed with an exact rational atanh series and explicit tail. On x≥16 the derivative remainders are at least k₁, k₂, by convexity of f and the maximal log slopes c,.835+δ divided by 16. All top s Gram roots are ≥16, and their total excess beyond 16 is ≥W. Transfer cu, respectively φ+δu, by weak log-majorization from squared singular values to squared eigenvalue moduli; each transferred function is convex increasing, vanishes at 0, and the top s tangent excess is retained. The residual sum of u is ≥2α ln2. The archived exterior-circle inequality is V≤2.074m+2Σφ(u)−1.16 α ln2. Substitution gives the displayed result with the extra 4δ, without reusing energy. The initial scalar facts f≥0 on x≤1 and f(16)>F for the two old families are taken from their cited exact Gram certificates. The four new families certify these facts directly.

Verification: [two old families](evidence/mixed-angular.py) ([receipt](evidence/mixed-angular.log)), [four additional families](evidence/three-gram.py) ([receipt](evidence/three-gram.log)), and [independent six-row rational check](evidence/mixed-angular-independent.py) ([receipt](evidence/mixed-angular-independent.log)). The two scripts are companion files. Every decimal in this note denotes a terminating rational.
