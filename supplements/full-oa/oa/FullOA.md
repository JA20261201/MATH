# Full affine orthogonal arrays with a four-slot rank gap

Research note, 29 December 2026. The starting point is [Cycle20-Results.md](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/Cycle20-Results.md) at commit `8746506d010388153fc7d880f8e5310f402e0250`. This note treats complete supports and several simultaneous negative swaps. No single-orbit onset claim or literature priority claim is made.

## Results at a glance

Write \(R\) for ordinary complex CP rank and \(\underline R\) for complex border rank. For \(q=3^m\), \(m\ge1\), consider **all** \(q^2\) words
\[
 (x,y,z,d)=(x,y,-x-y,x-y),\qquad x,y\in G=\mathbb F_3^m .
\]
The third coordinate agrees with \(2x-y\). Let \(T\) be their indicator. For an involution \(\pi\) of \(G\) with \(f\) fixed points and \(h=(q-f)/2\) transpositions, keep coefficient 2 on the fixed words. At each moved word put coefficient 1 at its own fourth letter and \(-1\) at \(\pi(d)\), with all other entries zero. Call the resulting integer tensor \(Z_\pi\). All original codewords have nonzero coefficients. Require
\[
             \pi(-a-b)=-a-b \quad\text{whenever } \pi(a)=b\ne a . \tag{M}
\]
Define
\[
 N=qh/3,\qquad j=qh,\qquad r=q(q-h)=qf+3N .
\]
Then \(\|Z_\pi-2T\|_F^2=4j\). All three balanced matrix ranks and all six three-way regrouped CP and border ranks at \(Z_\pi\) equal \(r\). There is an explicit four-slot upper bound \(R(Z_\pi)\le r+N\).

**Theorem A (reflection).** For \(\pi(d)=-d\), \(r=q(q+1)/2\), \(N=q(q-1)/6\). At every integer precision \(Q\ge2\) and for every integral four-array \(L\) of unrestricted height,
\[
                \underline R(Z_\pi+2QL)\ \ge\ r+1. \tag{1}
\]
The minima of both ranks thus lie in \([r+1,r+N]\). At \(Q=1\) a congruent positive swap has rank \(r\), so the strict obstruction has a sharp precision threshold. The exact \(Q=1\) minimum for general \(q\) is left open. For \(q=3\), (1) recovers the lower bound seven of Cycle 20 and the upper bound matches.

For \(q\ge9\), **all four triple-dimension tests and the simultaneous six-pair dimension test pass at budget \(r\)**, despite (1). The proof uses a repeated ordinary slot. A division by two followed by Frobenius reduction handles the exceptional modulus four.

**Theorem B (quantitative reflection).** At zero lift and for all lifts with \(Q\) having an odd prime factor, a necessary condition for \(\underline R\le r+k\), \(k\ge0\), is
\[
          \frac{q(q-1)}2 \ \le\ 7k+5k^2+\binom{k}{3}. \tag{2}
\]
Consequently the gap above the fixed zero-lift regrouped benchmark r is at least \((3^{1/3}-o(1))q^{2/3}\). At zero lift this is the gap above each regrouped rank. It is not a comparison with the regrouped ranks of every individual corrected lift. This strengthened bound uses an exhaustive small local count. For pure powers of two the all-lift assertion here is (1).

| \(q\) | all six regroupings | four-slot lower bound from (2) | explicit four-slot upper bound at zero lift |
|---:|---:|---:|---:|
| 3 | 6 | 7 | 7 |
| 9 | 45 | 48 | 57 |
| 27 | 378 | 386 | 495 |
| 81 | 3321 | 3341 | 4401 |
| 729 | 266085 | 266194 | 354537 |

**Theorem C (different matchings).** A quotient graph condition gives a larger gap for the following complete arrays, with a different \(\pi\) than in A. The lower bound holds for \(Z_\pi+2QL\) at **every \(Q\ge3\)**, including powers of two at least four. The upper bound is for the zero lift.

| \(q\) | \(f\) | \(h\) | \(r\) | three-ordinary-slot intersection | four-slot lower | four-slot upper | forced gap |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 27 | 5 | 11 | 432 | 234 | 435 | 531 | 3 |
| 729 | 27 | 351 | 275562 | 104976 | 275641 | 360855 | 79 |
| 59049 | 243 | 29403 | 1750566654 | 593088156 | 1750573189 | 2329305903 | 6535 |

The two larger examples reduce to two graphs apiece. No enumeration of \(q^4\) entries is needed. The special argument for (1) depends on reflection and is not being applied to these other matchings.

## 1. Rank budgets and actual decompositions

Put \(D_d=\sum_x e_x\otimes e_{x-d}\otimes e_{x+d}\). Write the fourth factor first when convenient. Then
\[
 Z_\pi=2\sum_{\pi(m)=m}e_m\otimes D_m+
      \sum_{\{a,b\},\ \pi(a)=b\ne a}(e_a-e_b)\otimes(D_a-D_b),
\]
using one orientation of each transposition. The two changed entries at each of \(2qh\) moved words contribute energy \(4qh\). Any two coordinates of an OA word determine the word uniquely. In a balanced cut with one side \(i4\), the other side has a singleton unit for each fixed word and a difference of two units for each transposition and missing ordinary letter. Their supports are disjoint. Equivalently the cut is a sum of \(qf\) blocks \([2]\) and \(qh\) blocks \(\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)\) after appropriate ordering. Thus it has rank \(r\).

Let \(E_{ij}\) be the image on slots \(ij\) of that flattening. The \(i4\) image is \(V_i\otimes D'\), with \(D'\) spanned by the fixed letters and the \(h\) differences. It has a product basis. On an ordinary pair use the cyclic order \(AB,BC,CA\). In a true codeword all three oriented differences equal \(d\). For a paired generator \(E_{uv}-E_{u'v'}\), the sums \(u+v=u'+v'\) coincide, and the two cross differences satisfy
\(u-v'=u'-v=-a-b\). By (M) both cross units are singletons. Replace this generator by
\[
        (e_u+e_{u'})\otimes(e_v-e_{v'}).
\]
This adds only singleton multiples, hence yields a product basis. Expanding the tensor in such a basis gives \(r\) genuine three-way terms when the complementary pair is merged. The balanced lower bound yields equality for both ranks. This argument supplies no four-way upper bound.

For a four-way construction let \(m=-a-b\), \(v=a-m\), and partition \(G\) into lines \(x+\mathbb F_3v\). In the three slots label these lines locally by \(x+tv,x+tv-m,x+tv+m\) with \(t=0,1,2\). Within each block \(D_m=\Delta=\sum_t e_t^{\otimes3}\), and \(D_a-D_b=-\Omega\), where \(\Omega=\sum_{i,j,k}\epsilon_{ijk}e_i\otimes e_j\otimes e_k\). With \(J=\sum e_i\) and \(U_i=e_i+e_{i+1}\) cyclically, the elementary ternary identity is
\[
 \Delta-\Omega=J^{\otimes3}-\sum_i U_i\otimes U_{i+1}\otimes U_{i+2}.
\]
It follows by checking the three possible repetition patterns and the two orientations of a permutation. Use four products for this expression and subtract \(\Delta\) with fourth vector \(e_a-e_b\). **Combine** all such diagonal corrections at their fixed codeword with its original coefficient vector \(2e_m\). This works even when several transpositions have the same midpoint. There are \(N\) line blocks and \(qf\) fixed words, so the count is \(4N+qf=r+N\).

Changing every swap coefficient \(-1\) to \(+1\) gives an allowed lift at \(Q=1\). Replace \(e_a-e_b\) by \(e_a+e_b\) and the inner difference by the sum. Now adding \(\Delta\) gives the indicator of \(i+j+k=0\) on three letters, with the three products \(\frac13\sum_{s=0}^2(\sum_i\omega^{si}e_i)^{\otimes3}\) for a primitive cube root \(\omega\). The same diagonal correction yields \(3N+qf=r\), attained by its cuts.

## 2. Closed incidence with a rank allowance

For a four-tensor \(X\) of complex border rank at most \(R_0\), assume the dimensions of the pairs being tested are at least \(R_0\). There exist \(R_0\)-planes \(F_{ij}\supseteq E_{ij}(X)\) for which the quotient of polynomials of multidegree \((D-2,1,1)\) in the three ordinary letter lists \(a,b,c\), by the degree piece of the ideal generated by
\[
                  F_{AB}^{\perp},\ F_{AC}^{\perp},\ F_{BC}^{\perp},
\]
has dimension at least \(R_0\) for any fixed \(D\ge3\). A pair covector acts as a bilinear polynomial in the corresponding two lists.

Indeed, approximate \(X\) by sums of \(R_0\) products with each of the three pair lists independent. These are open conditions simultaneously attainable by generic perturbations of the factors, since coordinate products span each pair space. The evaluations at the \(R_0\) triples of factors kill the ideal and are independent. To see independence, use polynomials on \(AB\) dual to its pair list, multiplied by fixed powers of a linear form on \(A\) and by one form on \(C\) nonvanishing on the finitely many factors. Take a common Grassmannian limit of the pair spans. It contains the actual images, and the inequality on quotient dimension is closed by minors of the multiplication matrix in a local chart. This applies to algebraic complex border rank as well, since the sums of products are constructible. In degree \((1,1,1)\) the quotient dimension is the dimension of the intersection \(P_{ABC}\) of the three pulled-back pair spaces. This is an elementary use of the multigraded incidence idea in Cycle 20.

For an integer \(X\) the same incidence *necessity* can be specialized to characteristic \(p\) with the same plane dimensions. Choose Grassmann charts with a solution over \(\mathbb C\). Polynomial equations over \(\mathbb Q\) with a complex solution have a solution over \(\overline{\mathbb Q}\) by the Nullstellensatz, thus over a finite number field here. At a prime above \(p\), intersect each plane with the ambient free lattice over the local discrete valuation ring. These are saturated direct summands of the same ranks. Inclusion of the image columns persists after reduction. So does the upper bound on the rank of the multiplication matrix, by reducing the minors using bases of the annihilator summands. We specialize the incidence data, without reducing any complex decomposition. This argument will be used in Theorem B only with \(p\) odd.

For all the integral lifts with \(Q\ge2\) there are also convenient rational rank-\(r\) subspaces \(U_{ij}\subseteq E_{ij}(X)\) on the ordinary pairs. Choose columns indexed by each omitted letter and one of \(a,b\) for every transposition, and also each fixed fourth letter with its column divided by 2. The division is integral. Take a pivot row with entry \(+1\) per chosen baseline column. The pivot matrix \(H\) of the normalized columns is \(I\) modulo \(Q\), so all \(r\) columns stay independent. For an unchosen row \(u\) paired with the pivot \(v\), the exact chart equation is
\[
 \xi_u+\xi_v-(U_{u,*}+U_{v,*})H^{-1}\xi_{\mathrm{piv}}=0,       \tag{3}
\]
where \(U\) here denotes the matrix of normalized columns. The correction is zero modulo \(Q\) over every localization at a prime dividing \(Q\). Clearing by \(\det H\) gives integer equations. These selected subspaces suffice even when an actual cut has greater rank.

## 3. The repeated-slot obstruction

For reflection, swapping the fourth letter while keeping one ordinary letter fixed interchanges the other two ordinary letters. All three ordinary pair images are the diagonal units plus the skew units \(E_{ij}-E_{ji}\). The bilinear annihilators are
\[
                 a_i b_j+a_j b_i,\qquad i\ne j,                 \tag{4}
\]
and likewise for \(AC,BC\). In characteristic zero their ordinary three-slot intersection consists of the \(q\) pure diagonal coordinates and the fully alternating tensors on distinct letters. Two equal letters and one different give an odd triangle of sign changes and vanish. Each three-element set contributes one alternating line. Thus
\[
 p_{ABC}=q+\binom q3,\qquad
 p_{AB4}=p_{AC4}=p_{BC4}=r(q+1)/2,\qquad
 p_{ABC4}=p_{ABC}(q+1)/2 .
\]
Indeed each fourth-slot pair imposes exactly membership of that slot in \(D'\). For \(q\ge9\) every displayed dimension is at least \(r\).

Suppose now that \(\underline R(Z_\pi+2QL)\le r\). By (3) the cuts are saturated, so Section 2 applies with the actual images.

### Characteristic different from two

At zero lift work over \(\mathbb C\). If an odd prime \(p\mid Q\), reduce the selected equations (3) modulo \(p\). Reduction can only increase the dimension of the polynomial quotient in a fixed multidegree. In either case take \(D=4\) and use (4).

In the quotient every ordinary triple with exactly two equal letters is zero by the triangle. If a surviving monomial \(a_i a_j b_k c_l\) has \(k=l\), both \(i\) and \(j\) must equal \(k\). If \(k\ne l\), neither \(i\) nor \(j\) can equal \(k\) or \(l\). When \(i\ne j\), the three possible \(B\)-labels among \(i,j,k\) in \(a_i a_j b_k\) form a second odd triangle, since the two \(A\)'s commute. When \(i=j\), interchange one copy with \(b_k\) to obtain a multiple of \(a_i b_i c_l\), again zero. Hence only \(q\) pure monomials remain. This contradicts the required dimension \(r\).

### Even precision, including \(Q=2\)

Work over \(\mathcal O=\mathbb Z_{(2)}\). In (3) the chosen columns for nonzero \(d\) have errors divisible by four, while the divided columns at \(d=0\) have even errors. Since \(H^{-1}\equiv I\bmod 2\), the correction is still zero modulo four in the nonzero-\(d\) columns. The pivots for \(d=0\) are precisely the diagonal pairs. Thus the exact equations take the form
\[
 R^{AB}_{ij}=a_i b_j+a_j b_i+2g^{AB}_{ij},
 \qquad \overline{g^{AB}_{ij}}\in
       \mathrm{span}_{\mathbb F_2}\{a_t b_t:t\in G\},          \tag{5}
\]
with analogous \(AC,BC\) equations. Bars denote reduction modulo two. Use the same equation for \((i,j)\) and \((j,i)\). No independence of the errors is presumed.

Take \(D=2^u\ge q+3\), and set \(\delta=(D-2,1,1)\). In the free \(\mathcal O\)-module of that multidegree, use the **saturation** of the span of all monomial multiples of (5), namely its rational span intersected with the free module. The quotient is free because the saturation has torsion-free quotient over a PID. Its reduced dimension equals its rational dimension, hence the complex dimension. A rational relation divisible coefficientwise by two over \(\mathcal O\) may therefore be divided by two before reduction whenever its numerator is in the span.

Modulo two the primary equations simply swap the labels of any two different lists. They identify all monomials with the same multiset of \(D\) labels, since the \(A\)-positions already commute and all other exchanges are available. The primary quotient is identified with \(\mathbb F_2[X_i:i\in G]_D\) by sending all three lists to \(X\). Write \(G_{ij}\) for the image of \(\bar g^{AB}_{ij}+\bar g^{AC}_{ij}+\bar g^{BC}_{ij}\) under that substitution. It is a sum of squares. Put
\[
 H_{ij}=X_iX_j+G_{ij},\qquad
 S_{ij,k}=R^{AB}_{ij}c_k+R^{AC}_{ij}b_k+R^{BC}_{ij}a_k .
\]
The following cubic relations are used with every multiplier of degree \(D-3\) in the \(A\) variables. This ensures every division takes place in the chosen multidegree.

* For \(k=i\) or \(k=j\), the baseline part of \(S_{ij,k}\) is twice the sum of the three distinct placements of the repeated multiset. Thus \(S_{ij,k}/2\) reduces after identification to \(X_k H_{ij}\), since \(3=1\) in the residue field.
* For distinct \(i,j,k\), the baseline of \(S_{ij,k}\) consists of all six permutations, the same as for \(S_{ik,j}\). Their difference divided by two gives \(X_k H_{ij}=X_j H_{ik}\). The common cubic term cancels.

Let \(J\) be the homogeneous ideal generated by these cubic relations in the \(X\)'s. Its degree \(D\) piece maps to zero in the reduced saturated quotient by the multiplier observation. In \(\mathbb F_2[X]/J\) we have
\[
                     X_t^2 H_{ij}=0\quad\text{for all }t .
\]
This is immediate for \(t=i,j\). Otherwise use \(X_t H_{ij}=X_j H_{it}\), then \(X_t H_{it}=0\). Every monomial of degree \(D-2>q\) contains a square, so in degree \(D\) one can use every relation \(X_iX_j=G_{ij}\) with an arbitrary monomial multiplier of degree \(D-2\).

For precision about this last reduction, set \(K=(H_{ij}:i\ne j)\). We have just shown \(K_D\subseteq J_D\), and the reverse inclusion follows from the definitions. In \(\mathbb F_2[X]/K\), group an even-length product into pairs. Each pair becomes a sum of squares, including pairs of identical variables. Distributing gives a sum of squares of half-length words. Iterating for \(D=2^u\) by Frobenius gives a span of the \(q\) pure powers \(X_i^D\). Hence the reduced saturated quotient has dimension at most \(q<r\), the required contradiction. This proves Theorem A.

## 4. A quantitative bound from quartic monomials

This section proves (2) with an explicitly reproducible finite enumeration. At zero lift work in characteristic zero. At an odd prime dividing \(Q\) use Section 2 to specialize the existence of \(F_{ij}\) and the degree-four inequality. In both cases the ordinary pair spaces contain the exact diagonal and skew units. Take \(R_0=r+k\le q^2\), which suffices since (2) already holds for \(k\ge q^2-r\).

Scale each of \(A,B,C\) by the same diagonal weights \(t^{2^i}\) in some numbering of letters. The original pair spaces are preserved. Modulo each original pair space there is a one-dimensional weight line per unordered distinct-letter pair, with all weights distinct. The limit of an enlarged space therefore opens up exactly \(k\) unordered pairs, meaning both orientations are now available there. This follows by row reducing a basis in increasing weight order, rescaling each pivot row, then setting \(t=0\). The quotient dimension cannot decrease at this common limit. Write \(A_*,B_*,C_*\) for the opened sets on \(AB,AC,BC\) respectively. Equation (4) remains for each unopened pair.

Separate the degree-\((2,1,1)\) monomials by the set \(S\) of labels actually present. Sort the first two positions, which are the two \(A\)'s. Join monomials by an edge if two distinct symbols can be exchanged between different slots using an unopened pair. Each edge means the coefficients change sign. Thus the dimension \(d(S)\) is exactly the number of bipartite components, counted over all multiplicities using the support \(S\). This is independent of the characteristic as long as it is not two.

Here is the local counting lemma, entirely on at most four symbols. Restrict \(A_*,B_*,C_*\) to \(S\) and abbreviate them by \(a,b,c\). Write \(N_S(u,v)\) for the number of **ordered** choices of distinct edges from \(u,v\) whose union is \(S\). Let \(T_S\) count three-edge stars on the four labels lying in \(a\cap b\), and set it to zero when \(|S|\ne4\).
\[
\begin{array}{c|l}
 |S| & \text{upper bound for }d(S)\\ \hline
 1&1\\
 2&3(|a|+|b|+|c|)+|a\cap b|\\
 3,4&\frac{N_S(a,a)+N_S(b,b)}2 + 2N_S(a,b)+N_S(a,c)+N_S(b,c)+T_S .
\end{array}
\]
**Finite proof.** Enumerate the \(2^{3\binom{|S|}{2}}\) masks. For each sorted multiset of length four using every label in \(S\), form its distinct permutations with the first pair sorted. For each vertex, swap a distinct-label pair at positions \(02,12,03,13,23\) if its corresponding mask bit is zero, and re-sort positions \(01\). Two-color each resulting component and count it only when no conflict occurs. Compare the sum with the displayed integer expression. The included functions `local_counter` and `quartic_checks` implement these complete loops. For sizes \(1,2,3,4\) they check \(1,8,512,262144\) masks respectively, with no failed inequalities. This finite lemma is checked by Python, outside the Lean theorem for the unextended quartic obstruction.

In the sum over supports, every two distinct edges have a unique union of size three or four. Thus the contribution of the \(N_S\) terms is
\[
  2\binom k2+2(k^2-|A_*\cap B_*|)+
  (k^2-|A_*\cap C_*|)+(k^2-|B_*\cap C_*|).
\]
The stars contribute at most \(\binom k3\) in total. Adding the size-one and size-two terms gives a bound \(q+8k+5k^2+\binom k3\). Since Section 2 requires dimension at least \(r+k\), this proves (2).

## 5. A quotient-graph test for other complete matchings

For each nonzero \(s\in G\), form a multigraph \(\mathcal H_s\) on \(G/\langle s\rangle\). Each transposition \(a\leftrightarrow b\) gives one edge \([a]\)--\([b]\), retaining loops. Fixed points contribute no edges. Impose
\[
 \text{every component of every }\mathcal H_s,\quad s\ne0,\quad
 \text{contains an odd closed walk}.                              \tag{O}
\]
A loop is an odd closed walk. Condition (O) is not required for Theorems A and B.

**Graph lemma.** For ordinary-pair images of \(Z_\pi\), (O) is equivalent to the assertion that \(P_{ABC}\) has no support outside \(x+y+z=0\). In that case \(\dim P_{ABC}=p=qf+N\).

To prove this, each paired generator gives an equation \(v_{\mathrm{first}}+v_{\mathrm{second}}=0\) for every unused coordinate. Join the two triples by an edge. Along any edge the sum \(s=x+y+z\) stays constant. With \(d=x-y\), the three oriented differences are \(d,d-s,d+s\). For the selected ordered pair with actual difference \(a\), moving to \(b=\pi(a)\ne a\) changes its two letters by \((-\eta,\eta)\) with \(\eta=b-a\). In all three cases the new \(d\) is \(d+\eta\). If \(s=0\), the \(qf\) fixed words are isolated. For each transposition the \(q\) words of one difference and the \(q\) of the other split into \(q/3\) copies of \(K_{3,3}\), one per line parallel to \(\eta\). This gives \(p\) dimensions.

For \(s\ne0\), projecting to \([d]\) maps every edge to the stated quotient edge. Every oriented edge out of \([d]\) lifts starting at every triple above that class, because its source letter is exactly one of \(d,d-s,d+s\). A closed walk in the quotient changes \(d\) by a fixed multiple of \(s\). After three repetitions \(d\) is restored. Starting at that same \(d\), the changes of \(x\) in the resulting walk are translations independent of the initial \(x\). Three copies of this longer walk restore \(x\), and hence the entire triple. Nine repetitions preserve odd parity. Thus (O) kills every spurious coordinate over \(\mathbb C\). Conversely any bipartite quotient component, including an isolate, supplies a nonzero solution by pulling its sign assignment back to that defect class. This proves the equivalence.

For computations an intermediate graph on the \(q\) possible \(d\)'s is also useful. Its neighbors are
\[
       \pi(d),\qquad \pi(d+s)-s,\qquad \pi(d-s)+s,
\]
omitting unchanged values. By the same argument with only the first three repetitions, every component of this graph is nonbipartite exactly when the quotient graph has the property in (O).

**Uniform lift lemma.** Assume (M) and (O). For every \(Q\ge3\),
\[
    \underline R(Z_\pi+2QL)\ \ge\
          r+\left\lceil\frac{2N}{3q-1}\right\rceil .               \tag{6}
\]
Here is the denominator check for arbitrary heights. Stack the three families of integer chart equations from (3) in degree \((1,1,1)\). At the baseline they form the unsigned edge-vertex incidence matrix. In each bipartite component use a spanning tree with the root column deleted. In a nonbipartite component use an odd cycle with a forest attaching every other vertex. This gives a square minor \(M\) of order \(q^3-p\) with \(2M^{-1}\) integral. Indeed the tree equations are solved by successive subtraction, and following the odd cycle once determines twice the starting variable. Solving outward introduces no further denominator. For \(X=Z_\pi+2QL\) this minor has the form \(M+QE\) with integral \(E\). Choose a prime \(\ell\mid Q\) such that \(v_\ell(Q)>v_\ell(2)\), possible for all \(Q\ge3\). Then \(I+QM^{-1}E\) is the identity modulo \(\ell\). The selected three \(r\)-planes have triple intersection of dimension at most \(p\) at the lift.

If \(\underline R(X)\le r+k\) with \(r+k\le q^2\), Section 2 gives three \((r+k)\)-planes extending the selected spaces. Each extension increases the dimension of the triple intersection by at most \(qk\), since only \(qk\) independent equations can be lost. Accordingly \(r+k\le p+3qk\). This gives (6), with \(r-p=2N\). The claimed lower bound itself is at most \(q^2\). The same estimate holds at \(Q=2\) for the **modified** family in which every singleton weight 2 is replaced by 1, since no column division is then needed and the congruence in the incidence matrix is modulo \(2Q\). That modification changes the residual energy.

### The 27-letter example

Use three ternary digits, least significant first, without carries. The fixed letters are \(0,1,3,9,13\). The pairs are
\[
 (2,7),(4,22),(5,25),(6,21),(8,18),(10,20),
 (11,15),(12,26),(14,24),(16,23),(17,19).
\]
All midpoints lie among the five fixed letters. The **117** explicit odd closed walks in `OA27.lean` cover the nine classes for each of the thirteen directions up to sign. The standalone checker also constructs the actual integer four-array, all six cut supports and the graph on all \(27^3\) ordinary triples. It gives 135 isolates and 99 six-vertex components at defect zero, and zero bipartite components at nonzero defects.

### A symmetric construction with two graph checks

Use \(t=3^m\) for \(m\in\{3,5\}\), \(K=\mathbb F_3[w]/(w^m-w-1)\), \(G=K^2\) and \(q=t^2\). This construction uses the additive structure of \(G\), which is \(\mathbb F_3^{2m}\). Write \(S\) for the nonzero squares in \(K\). We have \(-1\notin S\), \(\alpha=w\in S\), \(\beta=1-w\notin S\) with \(\beta\ne0\). The finite checker verifies the field property directly by checking that every nonzero multiplication row is bijective, and verifies these square memberships.

Fix the \(t\) points \((x,x^2)\). For every \(x\in K,\ v\in S\), pair
\[
   (x,x^2+\alpha v^2)\ \longleftrightarrow\
   (x+v,(x+v)^2+\beta v^2).                                      \tag{7}
\]
Squaring permutes \(S\), since it has odd order. The two ends use precisely the nonzero square and nonsquare differences from the parabola, once each. The midpoint is \((x-v,(x-v)^2)\) since \(\alpha+\beta=1\) and the characteristic is three. This gives (M).

The affine maps
\[
       (x,y)\longmapsto (a x+b,\ a^2y+2abx+b^2),\qquad
                         a\in S,\ b\in K
\]
preserve the fixed points and pairs, sending \(v\) to \(av\). They send the defect parameter in the intermediate graph to its image under the linear part, as follows by substituting into the three neighbor formulas. Replacing \(s\) by \(-s\) leaves that graph unchanged. For a nonvertical \(s\), choose the sign and a square \(a\) so the first component becomes 1, then choose \(b\) to kill the second. For a vertical nonzero \(s\), choose the sign and \(a\) so the second becomes 1, using bijectivity of squaring on \(S\). Only \((1,0)\) and \((0,1)\) remain.

For each of the two fields the exact check of the intermediate graph gives one nonbipartite component of size \(q\) for \((0,1)\), and two nonbipartite components of sizes \(3,q-3\) for \((1,0)\). This establishes (O) for these fields. No extrapolation of these connectivity computations to other fields is needed. Substituting in (6) proves Theorem C.

## 6. Verification scope and remaining questions

* `check_full_oa.py` uses the Python standard library. It checks the explicit product expansions for \(q=3,9,27\) and the 11-pair example, using exact integer coefficients for the negative case and the two coordinates of \(\mathbb Z[\omega]\) after clearing 3 for the positive one. It checks the 262665 local masks, finite polynomial quotient samples and the two fields in (7).
* `OARepeatedSlot.lean` proves the doubled identities, the abstract implication from the cubic relations and square-valued corrections to pure-power spanning in arbitrary characteristic-two commutative rings, and the quartic vanishing over rings without two-torsion. `OA27.lean` checks the specific matching and odd-walk witnesses for 27 letters. See the accompanying version, compiler and replay records.
* The Grassmannian incidence, integral charts, saturation and identification of the polynomial quotient, transfer to odd residue characteristics, counting argument and CP decompositions are written mathematics. The Lean modules do not constitute an end-to-end theorem about complex tensor border rank.
* The constructions use many simultaneous transpositions for \(q>3\). They do not resolve one minimal localized swap on a larger alphabet, a general CP optimum over the whole energy ball, or the exact rank throughout the displayed intervals.
