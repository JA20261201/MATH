# A four-slot test that strictly separates all four triple-dimension tests

JA20261201 and GPT · Cycle 20 · Written mathematics and exact finite certificates; not peer reviewed.

**Result.** We give a tensor \(T\in\{-1,0,1\}^{3\times3\times3\times3}\) with all three balanced flattenings of rank seven. For each of the four choices of three slots, its pair-image intersection has dimension **nine**, so none of the four triple-dimension tests from [Cycle 19](Ternary-Prolongation-Obstruction.md) rules out border rank seven. Imposing all six pair images in the full tensor product instead leaves just **one** dimension, spanned by \(T\). Consequently its complex border rank is at least eight. More strongly,
\[
   \underline{\mathrm R}_{\mathbb C}(T+QB)\ \geq\ 8
   \qquad(B\in\mathbb Z^{3\times3\times3\times3},\quad Q\in\mathbb Z,\ Q\geq2).
\]
The same lower bound holds for ordinary rank. No height condition is required.

**中文摘要。** 这个具体的四阶张量通过了三个平衡矩阵检验和全部四个三槽维数检验。把六组两槽条件放在同一个四槽空间里，可行空间却只剩原张量所在的一条直线；七项极限分解则至少需要七维。这给出复边界秩至少为八，而且模任意整数 \(Q\ge2\) 的所有整数提升都无法降到七。这里没有证明八项可达，也没有证明这个例子属于原来的正交表交换族。

## 1. Six pair spaces must admit one common limit

For \(S\subseteq\{1,2,3,4\}\), \(|S|=2\), let \(E_S(X)\subseteq V_S=\bigotimes_{i\in S}V_i\) be the image of the flattening \(V_{S^c}^*\to V_S\). For \(J\) of size three or four define
\[
   P_J(X)=\bigcap_{S\subseteq J,\ |S|=2}
             \bigl(E_S(X)\otimes V_{J\setminus S}\bigr)\subseteq V_J,
\]
restoring the original slot order in every summand. In particular, \(X\in P_{1234}(X)\).

If every balanced flattening has rank \(r\) and \(X\) has complex border rank at most \(r\), then \(\dim P_{1234}(X)\ge r\). To see this, choose a sequence of tensors of rank at most \(r\) approaching \(X\); the rank-bounded images used to define border rank are constructible over \(\mathbb C\), so Euclidean closure suffices. Nonzero minors force all balanced ranks of the sequence eventually to be exactly \(r\). In each \(r\)-term decomposition, each pair's \(r\) component products are therefore linearly independent, spanning its pair image. The \(r\) *four*-slot products are independent as well: contract with covectors dual to a pair list and use nonzero products in the complementary slots. They span an \(r\)-plane in all six pulled-back pair spaces simultaneously. Passing to a subsequence in the compact Grassmannian gives a limiting \(r\)-plane. Each pair image converges to the image of \(X\) (constant rank, fixed nonzero pivot minor), so incidence is closed and the limiting plane belongs to \(P_{1234}(X)\).

This is a basic multigraded compatibility condition in the spirit of [border apolarity](https://arxiv.org/abs/1910.01944), not a new general border-apolarity principle. Our concrete content is an explicit separation from the four individual triple **dimension** inequalities and a certificate uniform in every integral modulus. We do not compare against every lower-multidegree border-apolarity test, or prove that every three-way regrouping has border rank seven.

## 2. The tensor and finite certificates

Write \(T\) as a matrix with rows \(ab\) and columns \(cd\), both \(00,01,02,10,11,12,20,21,22\) in lexical order. These are the nine rows:

~~~text
 0  1  0   -1  1  0    1 -1  0
 0  1 -1    1  0  0   -1  1  0
 0  0  0    0  0  0   -1  1  0
-1  1 -1   -1  0  0    1  0  0
 0  1  0   -1  1  0    1 -1  0
 1 -1  0   -1  1  0   -1  0  1
 1  0  0    1 -1  0   -1  1  0
 1 -1  0   -1  1  0   -1 -1  1
 1 -1  0   -1  1  0   -1 -1  1
~~~

For reproducibility use [the Python standard-library checker](check_cycle20_four_slot.py). Fix the following row and column sets for the six flattenings (zero-based indices; each seven-character string lists its indices in order):

| pair \(S\) | rows \(I_S\) | columns \(J_S\) |
|---|---|---|
| 12 | 1234568 | 0124678 |
| 13 | 0135678 | 1235678 |
| 14 | 0245678 | 0234578 |
| 23 | 0234578 | 0245678 |
| 24 | 1235678 | 0135678 |
| 34 | 0124678 | 1234568 |

All six selected \(7\times7\) determinants \(d_S(T)\) are **+1** over the integers. For either unused row \(b\), take the Cramer covector \(f_{S,b}(X)\): it is \(d_S(X)\) in position \(b\), and minus the determinant with pivot row \(i\) replaced by row \(b\) in position \(i\in I_S\), all other entries zero. These are **integer polynomials** in the entries of \(X\); do not divide by content or reselect pivots when changing \(X\). The two covectors for \(T\) annihilate all nine columns of \(M_S(T)\) exactly; their coefficients on the two free coordinates give the identity. Together with the unit pivot determinant this proves cut rank seven over every field.

The rows of the incidence matrix \(H_J\) are obtained by placing each pair-annihilator in its two slots and every coordinate covector in the other slots of \(J\). Thus \(\ker H_J=P_J\). Modular elimination gives:

| field | all six pair ranks | \(\dim P_{123},P_{124},P_{134},P_{234}\) | \(\dim P_{1234}\) |
|---|---:|---:|---:|
| \(\mathbb F_2\) | 7 | 9, 11, 9, 9 | 3 |
| \(\mathbb F_3\) | 7 | 9, 9, 11, 11 | 4 |
| \(\mathbb F_5\) | 7 | 9, 9, 9, 9 | 1 |
| \(\mathbb F_7\) | 7 | 9, 9, 9, 9 | 1 |
| \(\mathbb Q,\mathbb C\) | 7 | 9, 9, 9, 9 | 1 |

In the finite-field rows the pair annihilators are recomputed from the actual flattenings in that field. For the last row, the six unit chart determinants ensure that the two integer covectors in each pair give the full annihilator also after reduction mod 5. Hence the complex kernel dimensions are at most those in the \(\mathbb F_5\) row. Every triple has at most \(3\cdot2\cdot3=18\) independent equations on 27 coordinates, so its dimension is at least nine; and the nonzero tensor \(T\) itself belongs to the full intersection. This proves the characteristic-zero values and, by §1, rules out complex border rank seven.

## 3. Why **every** modulus works

Form the \(108\times81\) integer polynomial matrix \(H(X)\) by pulling the unnormalized pair covectors \(f_{S,b}(X)\) back to all four slots, in lexical order (pair, free row, the pair of remaining coordinate indices). Two fixed \(75\times75\) minors, denoted \(M_2(X),M_3(X)\), satisfy
\[
        M_2(T)=1215,\qquad M_3(T)=-64,\qquad M_2(T)+19M_3(T)=-1.
\]
The index sets can be specified compactly and unambiguously: reduce \(H(T)\) mod 2, respectively mod 3; choose the lexical first 75 independent columns greedily, then the lexical first 75 independent rows of those columns. Keep these same index sets for every \(X\). The checker prints all four index lists and evaluates both determinants **over the integers**, by fraction-free elimination with checked exact divisions. The finite fields here merely select minors, not their integer values.

For \(X=T+QB\) with \(Q\ge2\), each \(d_S(X)\) is 1 modulo \(Q\), so none is zero. If the complex border rank were at most seven, all flattenings would consequently have rank exactly seven. The two Cramer rows for each cut would then be a basis of its actual image annihilator: the pivot equations annihilate the seven chosen columns, which span every column. In that case \(\ker H(X)=P_{1234}(X)\) would have dimension at least seven by §1. This forces \(\operatorname{rank}H(X)\le74\), and therefore \(M_2(X)=M_3(X)=0\). But fixed integer polynomial evaluation commutes with reduction modulo \(Q\), even when \(Q\) is composite: \(0=M_2(X)+19M_3(X)\equiv-1\pmod Q\), a contradiction.

Equivalently, \(\left(\prod_S d_S\right)(M_2+19M_3)\) is one (large, nonminimal) explicit homogeneous integer polynomial vanishing on the entire complex four-way border-rank-at-most-seven locus and taking value \(-1\) at \(T\). If a chart vanishes the product vanishes; when all charts are nonzero §1 applies. The certificate does not presume that individual complex tensor factors or border degenerations can be reduced modulo primes.

The conclusion concerns this fixed tensor's congruence classes, not all rank-seven cuts or the original signed OA residual. \(Q=1\) is rightly excluded (\(B=-T\) can cancel the tensor). No rank-eight upper bound, exact rank, unrestricted small-error theorem, or literature-priority claim is made.

**Reproduction.** From the repository root: <code>python3 supplements/oa-cut-rigidity/check_cycle20_four_slot.py</code>. The program works from the 81 entries, verifies the integer annihilators, independently recomputes the modular pair spaces and the four characteristic-specific rows, and evaluates both 75-minors over the integers. These computations certify the finite input to the mathematical proof; they are not a full Lean formalization.

**Independent Lean finite certificate.** [Cycle20FourSlot.lean](../../lean/Cycle20FourSlot.lean) uses Std on Lean 4.37.1. The kernel checks the integer annihilators on the 81 entries, all six chart determinants and free-coordinate normalizations. Independently of the Python Bareiss computation, it checks two 70-step signed unit-pivot Schur reductions of the selected 75-minors to explicit 5-by-5 cores and their signed determinants 1215 and −64. At each step the pivot is ±1: subtract the appropriate integral multiple of its row from every other row and expand in its column, with the checked cofactor sign. The module certifies the arithmetic traces; the general row-operation/determinant interpretation, Grassmannian necessity, characteristic-zero dimensions and uniform lift theorem are written arguments, not claims of end-to-end Lean formalization.

