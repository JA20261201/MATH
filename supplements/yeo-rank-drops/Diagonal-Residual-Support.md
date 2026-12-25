# Diagonal residual stratification sharpens the uniform size reduction

JA20261201 and GPT · Written proof, not peer reviewed.

The uniform base-four reduction of [Primitive-Islands](Primitive-Islands.md) can be improved from 106.43R to 93.144R without losing any high Smith deficit or capped-length deficit. The proof only changes the estimate for the number of defect coordinates, not the admitted transformations or the signed-host classification.

Use the same least-dimension, then least-energy representative, with A integral, C=4I+A, P the orthogonal projection onto ker C, Z=A+4P, and R=||Z||²_F. Every incident energy I_i is at most 15. The clean exterior O has zero rows and columns of Z. Write D for the remaining coordinates. Partition D into nonsymmetric labels D_a and two classes of symmetric labels D_0,D_1, as follows:
```
 L=A(A+4I),
 D_0={i in D symmetric: L_ii=0},
 D_1={i in D symmetric: L_ii!=0}.
```
The identity AP=−4P gives L=(4I+A)Z globally. Only on symmetric columns i do we use L e_i=(4I+Z)Ze_i. On such a column, PZe_i=0 because ZP=0 and Z_i is symmetric. All estimates below use only this column identity.

Let R_0,R_1,R_a denote the squared row masses of Z in those three classes, with sum R. Put N_i=|D_i|, M=|D_a|. The previously proved skew bound gives M≤4R_a.

### A lower charge and a lower degree

For a symmetric label i, let r_i=||Ze_i||², which also equals its row mass. Then
```
 L_ii=||Ae_i||²+4A_ii = r_i+4Z_ii.
```
For i in D_1 the left side is a nonzero integer, so 1≤r_i+4√r_i and r_i≥(√5−2)². Consequently N_1≤(9+4√5)R_1 < 17.95 R_1 if R_1>0; the weak version holds also for R_1=0.

For i in D_0, let s=−A_ii. The identity ||Ae_i||²=4s forces integral 0≤s≤4. If s=0 the row and column vanish; AP=−4P then implies the corresponding projection row vanishes and i is clean. If s=4, its diagonal square alone costs 16. Thus s is 1, 2 or 3, and the off-diagonal squared mass is 4s−s²≤4. Every nonzero entry costs at least one, so i has at most four weak neighbors. A general symmetric label has at most seven weak neighbors, since its off-diagonal paired entries count twice in I_i; any nonsymmetric label has at most fifteen.

### Charge nonzero off-diagonal entries

For i in D_0, L e_i cannot vanish: otherwise A e_i belongs to ker C, and symmetry with AP=−4P implies A e_i=−4P e_i, contrary to i in D. Pick any j(i) with nonzero integer L_{ji}. Since the diagonal vanishes, j(i)≠i. It is at weak graph distance at most two from i in A and lies in D, since the clean rows of Z are zero in the symmetric-column formula for L. Every such target satisfies
```
  1 ≤ (4+||Z^t e_j||) √r_i.
```
For a symmetric j, each weak neighbor k accounts for at most six D_0 targets other than j. If k is in D_0, count itself and at most three other neighbors; if k is symmetric but not in D_0, count only its at most six neighbors excluding j. If k is nonsymmetric, its at most seven symmetric neighbors already include j, leaving at most six. For nonsymmetric j, each neighbor accounts for at most seven symmetric targets: a symmetric intermediate label has at most six other neighbors plus itself, and a nonsymmetric intermediate label has at most seven symmetric neighbors. Thus j in D_0 accounts for at most 24 choices of i, j in D_1 for at most 42, and j in D_a for at most 105. Summing and applying Cauchy–Schwarz yields
```
 N_0 ≤ 4√(N_0 R_0) + √(R_0(24 R_0+42 R_1+105 R_a)).
```

### Exact rational dimension bound

Young's inequality gives 4√(N_0 R_0) ≤ (2/5)N_0+10R_0. With t=51/10, apply 2√(xy)≤t x+y/t to the second square root. Solving for N_0 and adding N_1 and M gives, after clearing denominators,
```
 1020 |D| ≤ 25335 R_0 + 25309 R_1 + 21580 R_a.
```
Here the rational upper bound 17.95 for 9+4√5 is valid since (8.95/4)²>5. The established boundary estimate gives 12n≤45|D|+11R_a. Thus the coefficients of R_0,R_1,R_a in the bound for n are respectively 25335/272, 25309/272, 4093/51, each strictly less than 93144/1000. For R>0 this proves
```
 n < 93.144 R.
```
R=0 still has the empty representative. The same original residual budget and simultaneous deficit domination hold by the choice of representative. The result is a finite reduction in terms of R, not an unconditional bound independent of R, nor an exclusion of any particular positive q33 deficit.

[Conditional arithmetic check](../../lean/Cycle75Support.lean) uses integer quantities after clearing a common positive denominator for the rational masses and counts. The graph and projection reasoning is a written proof, not machine-formalized.
