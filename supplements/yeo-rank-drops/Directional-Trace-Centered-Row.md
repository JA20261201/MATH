# A translated first-transfer bound excludes the fifth finite high factor in all nullities

JA20261201 and GPT · Written proof and finite exact certificate. Not peer reviewed or formally verified in Lean.

**Theorem.** At d=4, q=32 an integral square A with E<16h and a defective eigenvalue −4 must have **at least six nonzero** Smith factors of 4I+A divisible by 2³⁴. There is no hypothesis on dimension or nullity. Nothing is concluded about a semisimple deficit, the existence of any deficit, or general precisions. The earlier [directional flag](Directional-Defective-Any-Nullity.md) excludes H≤4 and H=5,R≤77; the [output row flag](Directional-Row-Split.md) excludes H=5,R=78. Here H=h−s and R=E−16s. We exclude the single remaining reserve R=79 for H=5 using a translated factorization and its integral trace.

## Integral trace controls a correlation

Use A=[−4I,U;0,X], W=im X, unit z∈W with Xz=−4z, P the orthogonal projection on W′=W∩z⊥, t=dim W′=r−1, D=R−16, v=||Uz||², w=||U||²_F−v, k=D−v. Put Z=PX|_{W′}, an endomorphism of W′. Then τ=tr Z=tr X+4 is an integer. In fact W is invariant and the residual quotient by W has zero induced action; on W the z-line is invariant with eigenvalue −4. Hence the eigenvalues of Z, including multiplicities, are precisely the residual eigenvalues of X on W after removal of this −4. Its characteristic polynomial is monic and integral: divide the integral monic characteristic polynomial of A by the corresponding powers of (x+4) and x, with division by monic integer polynomials. This assertion is about coefficients; the orthogonally projected entries themselves need not be integral.

Schur triangularization gives that the sum S of squared moduli of the nonzero eigenvalues of Z is at most ||Z||²_F≤||X||²_F−16=k−w. If their count is m>0, their absolute product is at least 1, being the modulus of a nonzero integer coefficient; AM–GM implies S≥m. Thus |τ|≤√(mS)≤S≤k−w. For m=0 the same trace bound is immediate.

## Translated splitting

Let F=[−(4/5)U;Xᵀ], b=||Xᵀz||²−16≥0 and J=k−9w/25. Put U′=U|_{W′}, so ||U′||²_F≤w. For the first-transfer map T=AᵀY on W′, direct block multiplication gives the exact identity
```
T|_{W′} = (F|_{W′})(4I+Z)
          + [0 ; Xᵀz] (zᵀX|_{W′})
          + [(4/5) U′(Z−I) ; UᵀU′].
```
To check the top row, the Z-terms cancel and the I coefficient is −(4/5)·4−(4/5)=−4. To check the bottom, X(W′)⊂W=W′⊕span(z). This is why no term on W⊥ is omitted. The translation is deterministic, not an empirical sign or random correlation.

Set L²=16t+k−w+8τ. Then ||4I+Z||²_F≤L²; ||Z−I||²_F≤k−w+t−2τ. Since ||Xᵀ|_{W′}||²_F≤k−w−b and ||U′||²_F≤w, we have ||F|_{W′}||²_F≤J−b. The z row of X on W′ has norm at most √b, since Xᵀz has component −4 along z. Frobenius product inequalities for the nuclear norm, its triangle inequality, and the rank-one row bound give
```
||T|_{W′}||_* ≤ L√(J−b) + √((16+b)b)
                + (4/5)√(w(k−w+t−2τ)) + √((v+w)w).
```
For J>0 and L/(2√J)>1, the first two terms have the explicit majorant
```
L√J + 4 / ( L/(2√J) − 1 ).
```
Indeed √(J−b)≤√J−b/(2√J) and √((16+b)b)≤4√b+b. Completing the square in √b gives the displayed bound for any b≥0. If an enclosing box makes substitution of this majorant invalid, it must not be pruned by it. In particular the implementation first replaces the pre-tangent L and J by rigorous upper bounds, THEN applies the tangent with those larger variables. It does not assume the rational majorant itself is coordinatewise increasing. Coupled with the output-row bound, either estimate supplies an upper S for the true nuclear norm; the squared volume is at most
```
16v(16+v+w)[S²(k−w)/t³]^t.
```

## Finite arithmetic

For R=79, the previously proved control covers r≥395. Of 394 lower ranks, 343 are closed by the original cap; r=80,…,130 are left. The remaining test uses a closed square in the real variables v,w for each rank and all integral τ between −floor(D−v_low−w_low) and its positive counterpart. A box passes when the previous row flag closes it, or when every possible τ closes via the translated bound. The dyadic endpoints (scale Q=2¹⁸) represent a cover of real quantities, not sample values. Square roots are rounded upward by integer arithmetic; in the denominator of the tangent bound L is instead rounded downward and √J upward; divide only when the resulting lower denominator is positive. See [exact binary certificate](evidence/directional-shifted-row.py) and [receipt](evidence/directional-shifted-row.log). There are 51 roots, 1,403 binary splits, 625 row-bound leaves and 829 translated-bound leaves (1,454=51+1,403), zero unresolved. Each upper is strictly less than the target 2³²⁰. With the previous R≤78 results this proves the stated all-nullity defective H≥6 obstruction.

**Additional capacity of the same test.** For H=6 the imported reserve reduction gives 91≤R≤95. Without changing any inequality, the same program run with arguments `6 91` and `6 92` excludes the first two values (threshold 2³⁸⁴); see [H6 receipt](evidence/directional-shifted-H6.log). At R=91, 409 ranks pass the original cap and the 45 remaining roots yield 482+167 leaves after 604 splits. At R=92, the counts are 398 ranks, 61 remaining roots and 738+1298 leaves after 1975 splits. Higher ranks satisfy r≥5R. Thus a defective H=6 deficit requires R∈{93,94,95}; no claim to have excluded or constructed these three.

[Independent rational quadtree](evidence/shifted_row_audit.py) with its arithmetic dependency [row split audit](evidence/row_split_audit.py): [R79 receipt](evidence/shifted_row_audit.log), 51 roots 2963 nodes, 1078 row leaves, 1157 translated leaves, 728 internal nodes; [R91 receipt](evidence/shifted_row_audit_6_91.log), 45 roots 1369 nodes, 842 row leaves, 196 translated leaves, 331 internal nodes; [R92 receipt](evidence/shifted_row_audit_6_92.log), 61 roots 4073 nodes, 1266 row leaves, 1804 translated leaves, 1003 internal nodes. Continuous boxes and all admissible integer traces covered, zero pending. Independent analysis verified the translated identity, integer trace interval and tangent inequality.
