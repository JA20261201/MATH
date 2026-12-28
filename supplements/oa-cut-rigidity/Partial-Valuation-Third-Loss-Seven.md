# Six unit errors are insufficient for the canonical ternary array at partial prime valuation

28 December 2026 · written proof with two exact finite support censuses and a linear-pencil certificate; not yet Lean-formalized. No external priority or peer-review claim.

## Theorem
Let \(T_{a,b,c,e}=[c=a+b,\ e=2a+b]\), with coordinates in \(\mathbb F_3\). Let \(d,Q\ge2\) be integers and \(X=dT+R+dQB\) for arbitrary integer tensors \(R,B\). Write \(E=\sum R^2\). If some prime p satisfies \(0<a=v_p(d)<b=v_p(Q)\), then **ordinary complex CP rank at most 6 or complex border CP rank at most 6 implies \(E\ge7\)**.

In contrast, the simultaneous relaxation requiring only the three balanced matrix ranks to be at most six has minimum energy exactly six when \(Q\mid d^2\), and at least seven when \(Q\nmid d^2\). Thus the common-grid CP obstruction is genuinely stronger than all balanced-cut rank tests, even on this small tensor. For instance \(d=2,Q=4\) lies in this regime. This theorem is a lower bound; energy seven attainment for general partial valuation is not claimed.

## 1. Equality in the contact bound

Each balanced flattening of T is a permutation matrix; label its rows and columns using the permutation so it becomes \(I_9\). The [contact inequality](Mixed-Precision-CRT-and-Contact-Inequality.md) proves \(E\ge6\) from one cut alone and, at equality, that six distinct signed unit cells form exactly three directed middle labels, each with one incoming and one outgoing edge; every edge goes from a source-only label to a middle, or from a middle to a sink-only label. No loops and no overlap between the source-only and sink-only label sets are allowed. Repetition of sources or sinks is initially permitted. Also \(Q\mid d^2\) is necessary at equality, using the nilpotent cube and local inverse argument in that result. These conditions are imposed for every cut on one common residual. No assumptions about a CP decomposition or its integrality are used here.

## 2. Exact simultaneous-support classification

Encode a cell by \(27a+9b+3c+e\), zero-based. Enumerate the three middle labels in the first cut; choose the incoming source for each and then an outgoing sink for each disjoint from all sources, allowing repetitions within either group. This produces exactly 819,000 supports. Retain the supports satisfying the same directed-path criterion on the second and third cuts: 7,464, then 96 remain. Every one of these 96 supports has six distinct row labels and six distinct column labels in all three cuts, as checked explicitly. Thus each cut consists of three vertex-disjoint two-edge paths spanning all nine labels.

For independent reproduction, a second enumeration starts from off-support cells with injective projection to every coordinate pair. It generates 7,128 six-cell supports, and the three path tests give 432, 120, and 96. The sets from the two procedures coincide. Both enumerations are implemented in the [exact checker](new-evidence/check_partial_valuation_energy_six.js); no probabilistic filters or numerical tolerances.

Write S,O,U for source, middle and sink sets in a cut. Partition the matrix by pivot rows S∪O and columns O∪U. In \(M_0=dI+R'\), this 6×6 pivot has determinant ±1, its two boundary strips are divisible by d, and its complementary Schur block on U×S is ±d³ at the three path-return cells and zero at the six other cells. The signs are determined by the corresponding two unit contacts. A perturbation \(dQB'\) changes this Schur block, modulo \(p^{2a+b}\), by the direct complementary block \(dQB'_{U,S}\) only; all terms from perturbing pivots or strips have another d or dQ factor. The pivot remains p-locally invertible, and rank at most six requires the Schur block to be zero. Hence on path-return cells \(B'\equiv\pm d^2/Q\bmod p^a\), and on the other six cells \(B'\equiv0\bmod p^a\). Here \(a<b\le2a\), since \(Q\mid d^2\). The path-return residue has valuation \(2a-b<a\) and is nonzero modulo \(p^a\).

Since the same B is used across cuts, a cell classified as a return in one and a non-return in another is impossible. The checker eliminates 72 of the 96 supports by these conflicting zero/nonzero congruences and identifies the remaining 24 precisely: select any one coordinate axis, shift by +1 or −1 in \(\mathbb F_3\), and omit one of the three initial symbol levels. Shift the six words at the other two levels along that axis. The checker compares the sets, not merely their cardinalities. Signs are not assumed equal.

For any \(Q\mid d^2\), an explicit simultaneous-cut witness is the shift on the last axis with unit signs +1, omitting level 2. Its R is +1 at cells 1,14,43,47,62,76, and B is \(-d^2/Q\) at cells 24,30,63 and zero elsewhere. In each cut the resulting matrix splits into three blocks

    [ d   1   0 ]
    [ 0   d   1 ]
    [-d³  0   d ]

each of rank two, yielding all three ranks six. This verifies the stated sharpness for the relaxation, not for CP rank.

## 3. A reusable linear flattening for CP and border rank

For an order-k finite-dimensional complex tensor V, fix a set D of modes and a finite nonempty family of oriented cuts \(P\subseteq D\). Put \(W=\bigotimes_{i\in D}H_i\), \(W_P=\bigotimes_{i\in P}H_i\). Denote by \(F_P(V):H_{P^c}^*\to W_P\) the ordinary flattening, and put \(A_P(V)=F_P(V)\otimes\mathrm{id}_{H_{D\setminus P}}\), with output factors ordered as W. Let \(\Delta:W\to\bigoplus_P W\) be the diagonal, and let \(\pi\) be quotient by its image, implemented by subtracting the first component from every other component. Define the linear matrix pencil
\[
K_D(V)=\pi\circ\operatorname{diag}_P A_P(V).
\]
Define \(J_D(V)=\bigcap_P\operatorname{im} A_P(V)\), the joint pair-fiber space. If \(L=\sum_P\dim H_{D\setminus P}\), rank-nullity gives
\[
\operatorname{rank}K_D(V)=
\sum_P(\dim H_{D\setminus P})\operatorname{rank}F_P(V)
-\dim J_D(V).
\]
Indeed the image before projection is the direct sum of the individual images, and its intersection with the diagonal is precisely the diagonal copy of J. For a nonzero pure product each flattening has rank 1 and J contains the nonzero product of its D factors. Hence \(\operatorname{rank}K_D(V)\le L-1\) for a pure product. By linearity and rank subadditivity, any tensor of ordinary CP rank at most r satisfies \(\operatorname{rank}K_D(V)\le r(L-1)\). The same holds for complex border rank by the vanishing of all larger minors of this fixed linear matrix. This avoids any assumption that ordinary CP rank is closed or an argument about degeneration over a non-Archimedean field.

For three ternary modes D and its three pair cuts, L=9, and K is a 54×81 integer linear pencil; border rank at most 6 implies rank(K)≤48.

## 4. All six-sign choices and all common lifts are excluded

Use D equal to the three unshifted axes for each of the 24 supports from Section 2. The checker supplies the following exact structural witnesses for every one of the \(24\cdot2^6=1,536\) signed residuals.

- In \(K_D(R)\), each nonzero column is localized at a single D-word w and is one of the three signed difference-quotient columns \((-1,-1), (1,0), (0,1)\) in the two rows over w. The available columns over each w have distinct cut indices. This is because each complementary pair projection of R is injective. At a word with t available columns the local block has rank \(\min(t,2)\), with a unit maximal minor. The total rank is exactly 48, and one 48×48 minor is a unit (±1) by choosing the local unit minors in each independent block.
- Some w has all three local columns. Take the vector x combining them with the matching signs so that each original component has the same coefficient; then \(K_D(R)x=0\).
- There is a row y above a different D-word with **no** residual columns, such that \(yK_D(R)=0\) and \(yK_D(T)x=\pm1\). The checker calculates this action exactly from the actual codewords and checks the latter signed unit coefficient. In particular x and y have integral entries. The certificate never uses the perturbation B or the values of d,Q.

Choose the 48 unit-pivot rows/columns, then add row y and column x. This compression of \(K_D(X)\) has a 49×49 block of the form

    [ M + O(p^a)    O(p^a) ]
    [ O(p^a)        ±d + O(dQ) ]

with \(\det M=\pm1\). Equivalently, divide the last row by d (its entries are integral multiples of d); modulo p the resulting matrix is block lower triangular with unit upper-left pivot and bottom-right ±1. More precisely, its Schur correction to the bottom-right entry has valuation at least 2a, because the pivot inverse is p-integral. Since \(p\mid d,Q\), \(v_p(dQ)>a\) and \(2a>a\). Thus the compressed determinant has valuation exactly a and is nonzero for **every** integer B. Consequently \(\operatorname{rank}K_D(X)\ge49\), a contradiction to border or ordinary rank at most six.

This completes the theorem: E<6 is excluded by the general contact inequality, exactly six is excluded by common-lift support rigidity plus the linear pencil, and the relaxation attains six when \(Q\mid d^2\).

## Reproducibility and limits

The companion [checker](new-evidence/check_partial_valuation_energy_six.js) independently enumerates both paths to the 96 candidates, verifies exactly 24 compatible supports, and checks the 1,536 signed pencil certificates using only small integer coefficients. A [second implementation](new-evidence/check_energy_six_dense_pencil.js) constructs dense pencil matrices and uses unimodular integer elimination on K(R) while applying the same operations to K(T); it independently verifies 48 unit pivots and a unit tangent in the remaining rectangle in all 1,536 cases. The local unit minors and the p-adic determinant argument above give the general all-d,Q,B proof without checking numerical d or Q values. This is a written and exact finite-certificate-assisted theorem, **not a Lean verification**. The linear-pencil inequality is valid over arbitrary finite-dimensional complex tensor spaces and is reusable for other border-rank bounds. For the canonical matched energy-four theorem, it also gives a written bridge from saturated pair-cut ranks to joint-space dimension in the existing ordinary lower proof; no joint Lean theorem or border-closure Lean claim is made here.
