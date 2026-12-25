# q33 saturation for every reducing kernel (all dimensions and drops)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Complete class theorem with independent exact native and hosted replay and separate source/proof audit. Let d=4, q=33, A integral square, C=4I+A, E=||A||², h count high Smith factors at modulus 2^35 (including zeros), K=ker C, s=dim K. Assume K reduces A, equivalently U=0 in the checked orthogonal block A=[−4I,U;0,X], equivalently eta=0 for R=E−16s>0. Then E≥16h, so F_k=16k within this class, all dimensions n≥k. No full q33 conjecture or equality classification asserted. Higher q follows from monotonicity.

## 1. Structural inputs

If E<16h, then h>a (algebraic multiplicity −4), H=h−s>0 and R>0, as in q34. With U=0 the matrix orthogonally splits −4I_s⊕X. X cannot have eigenvalue −4, since an eigenvector would be in K∩K⊥. Hence a=s exactly and g=0. Nil original zero-primary is the zero-primary Z of X, with J=rank N (N=X|Z), v=||N||²/R, j0=J/R. The original row-block energy E0≥vR; apply the independently audited norm-aware q33 nil-deficit criterion
 928j0−850v≤107
sufficient for saturation. Therefore a putative counterexample satisfies 928j0−850v>107. It also has j0−v>1/32: indeed if j0≤v+1/32 then 928j0−850v≤78v+29≤107 because v≤1.

For every j, full Gram (A^j)ᵀ A^j is integral, its monic integer characteristic factors off s copies of (t−16^j) from the reducing K block, leaving the monic integer characteristic of (X^j)ᵀ X^j. Strip exact zeros; the product of nonzero eigenvalues is a positive integer ≥1. Thus lambda_j=ln vol(X^j)/R≥0 (empty rank conventional). In particular r1/R=b1≤1 by determinant AMGM and ||X||²=R. Also η0=η_E=0, and exact multiplicity u of full Gram16 satisfies u≥s so t_m≤0. The independently audited signed Schur unit-resultant deficit row (C) in [signed Schur nil-deficit proof](Q33-Signed-Schur-Nil-Deficit.md) reduces to
 1.5(j0−v)+2.6 lambda_1≤1−b1.
Since lambda_1≥0, j0≤v+(1−b1)/1.5. If b1≥61/64, this gives j0−v≤1/32, contradicting the previous necessary inequality. Thus every remaining counterexample has b1<61/64. This uses the already audited scalar coefficient1.5, not an additional c=1.55 hypothesis.

## 2. Exact improved entropy budgets

The existing q33 checker uses unfiltered transfer orders REQ_j=(33−2(j−1))ln2/16 (implemented outward lower) and corrected raw U_j upper. In that proof every first X-volume entropy loss is controlled by U1−REQ1 because the unfiltered transfer separates the X factor, with unpenalized log-volume baseline (b1/2)ln(A0/b1). The new independent lambda_1≥0 bounds all the same X-volume entropy losses by (b1/2)ln(1/b1), since A0=1. Likewise the second chain's two X factors have unpenalized baseline b2 ln(1/b2); actual lambda_2≥0 bounds their joint entropy losses by this quantity, including the top-energy correction b2 ln u2 when u2 is the first-r2 X-energy fraction.

After the original raw transfer checks and the existing determinant adaptive loop, define virtual entropy budgets
 V1=min(U1,REQ1+(b1/2)ln(1/b1)),
 V2=min(U2,REQ2+b2 ln(1/b2)).
These are not claimed as new actual transfer upper volumes. They may replace U1,U2 in **only** the subsequent entropy loss/cap tests: umin (also lambda_2≤b2 ln(u2/b2) implies u2≥b2), rank-group KL prune, uUpper, first/joint entropy lines and second quotient-pair entropy lines, and the cheap dual using Pinsker first nil entropy. All these constraints apply to the same X quotient-chain factors and their determinant losses. The code leaves the original raw transfer checks, determinant update loop and independent filtered fF unchanged. If an independent pdet slack upper were negative, lambda_j≥0 would already contradict AMGM, so that branch is valid. Outward intervals use upper endpoints of slack.

## 3. Remaining exact outer domain and new rows

Existing q33 compact prechecks give b1>.7,b2>.45. Since b2≤b1<61/64 and eta=0, trace bound |tau|≤sqrt(b2)<1. The fresh root [.7,61/64] × [.45,61/64] × {0} × [−1,1] covers every not-yet-excluded candidate. Standard clamp and closed midpoint splits unchanged.

The standalone source [exact standalone source](evidence/q33-reducing-kernel-exact.js) is the independently audited q33 parameterization of the [q34 final checker](Q34-Unrestricted-Saturation.md) with only:
- new initial root (as above), finite cap/final exact assertions;
- virtual entropy budgets after raw transfer checks;
- added entropy upper line j0≤v+(1−b1)/1.5 (outward upper intercept);
- added FM rows g≤0 (prior g≥0 retained), j0−v≥1/32 and 928j0−850v≥107(1−16g), replacing j0 by its upper envelope aa·v+bb. The latter two are necessary constraints relaxed from strict. In fixed scale S they are [0,S−aa,bb−S/32] and [−1712 S,850 S−928 aa,928 bb−107 S] in g,v,RHS format. Upper substitution preserves direction because j0 coefficient positive. All existing arithmetic and FM elimination unchanged.

Hosted exact final source output [hosted receipt](evidence/q33-reducing-kernel-hosted.json):
{"count":699,"hist":[0,81,0,0,11,0,103,0,155,0],"left":0,"steps":349,"cache":10569,"pending":[]}
All 350 leaves terminal, visits=2·349+1, no unresolved/fail, exact expected count/assertions pass. The [native replay](evidence/q33-reducing-kernel-native.log) independently matches every field; separate source audit confirms the domain, arithmetic and virtual budget semantics. Therefore the excluded fresh low root plus analytic b1≥61/64 exclusion establish full reducing-kernel q33 saturation. The U=0 class allows arbitrary size, nonnormal X, nilpotency index and actual rank drops; no assertion for generic U≠0 or ideal q32.

Replay with `node evidence/q33-reducing-kernel-exact.js`. Source SHA-256 `aeebbc4f9a3f134abdc065bae4f19d878a9946ddde2b585c1e99c9975340a037`.
