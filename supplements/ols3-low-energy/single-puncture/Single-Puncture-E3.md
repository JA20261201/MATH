# Self-contained small-energy lower bounds for OLS3 punctures

**Recovery note. Not peer reviewed.** These small exact checks were reconstructed after loss of scratch storage; their byte digests are new. They independently recover the prior all-Q single- and double-deletion energy-three lower bounds. A new elementary cut-only check also closes the necessary full-target energy-four comparison, removing dependence on the much larger prior matched-energy census in establishing the sharp puncture theorem.

Use original ternary labels 0,1,2, \(T_{abcd}=[c=a+b,d=a+2b\pmod3]\), and let S be T with k specified codewords deleted. For any integer Q≥2, let \(X=R+QS+Q^2C\) with integer R,C and energy \(\sum R_z^2\). We prove:

1. Full target (k=0), E≤4: complex border rank≥6.
2. One deletion (k=1), E≤3: complex border rank≥6.
3. Two deletions (k=2), E≤3: complex border rank≥5.

All bounds are universal in Q and C. They imply the corresponding real/complex ordinary and border bounds.

## 1. Common cut reduction

The affine group of F3² acts by permuting slots and independently relabeling coordinates, since the four displayed forms represent the four projective directions. It is transitive on ordered distinct codeword pairs. Thus delete none, the origin m=(0,0,0,0), or both m and n=(2,0,2,2). Write P for the 9×9 balanced-cut chart of S, ordered by codeword labels: diagonal ones on the 9−k surviving words, zeros on the deleted words. The cut of X is \(Y=M+QP+Q^2D\) with residual cut M.

Suppose rank(Y)≤r, where r is 5, 5, or 4 in the three cases. The surviving diagonal minor of P+QD has determinant 1 modulo Q and therefore nonzero over the rationals. Thus rank(P+QD)≥9−k and rank subadditivity gives rank(M)≥9−k−r. These lower bounds d are 4,3,3 respectively. At our energy budget E≤d, M must have exactly d unit cells (±1) and rank(M)=d, so their rows and columns are individually distinct. Call the sets I and J. Independently permute rows and columns, and change signs of rows as needed to put these d cells in \(\operatorname{diag}(I_d,0)\).

In this chart the trailing block of P contains one signed unit for each surviving codeword label outside I∪J, in distinct rows and columns. Suppose there are at least r−d+1 such positions. Append those rows and columns to the d constant pivots; the resulting (r+1)-square minor of Y has its lower r−d+1 rows divisible by Q. After dividing them by Q, its determinant is ±1 modulo Q, by the block lower triangular shape with I_d and the selected signed permutation matrix on its diagonal. Thus it cannot vanish, contradicting rank(Y)≤r. At most r−d surviving labels lie outside I∪J; at least (9−k)−(r−d)=2d belong to this union. Since there are only 2d endpoints, all endpoints are distinct and surviving.

Every balanced cut therefore requires d disjoint directed arcs, with neither forbidden endpoint nor repeated endpoint. For k=1 or2, a residual cell cannot match a deleted word in two slots, since this would select the forbidden endpoint in at least one of the three balanced cuts. This is a necessary implication of ordinary or border CP rank≤r because every balanced cut rank is bounded by CP rank and its minors vanish on the secant closure.

## 2. Complete finite cut census

All input generation is direct from the codeword equations; no frozen support list is assumed.

- Full target: choose any four of nine row labels, any four of the remaining five column labels, and a bijection between them. This gives exactly C(9,4)C(5,4)4!=15,120 four-arc supports in the first cut. Since any pair determines a codeword, each chosen arc identifies one unique tensor cell. The second cut accepts 450; the third accepts **zero**. This finishes the full-target E≤4 lower, without a tensor pencil or a high-modulus argument.
- Single deletion: there are exactly 48 allowed cells (at most one match with m). All 17,296 triples are enumerated. Arc counts after successive cuts are 1,248, 192, 8. In flat order p=27a+9b+3c+d the final support triples are
  `13 46 61; 16 38 66; 17 34 78; 22 39 59; 23 51 73; 26 32 65; 35 37 48; 58 69 74`.
- Double deletion m,n: exactly 27 allowed cells and 2,925 triples. Counts are 96, 10, 2; final triples `16 38 66; 23 51 73`.

All signs remain possible at this stage, so there are exactly 64 single-deletion or 16 double-deletion input arrays. We now exclude all of them for *all* moduli, not just selected prime powers.

## 3. Integer pencil certificate

For any omitted tensor slot o, use the product H of the other three spaces (dimension27). For each of the other positions j, let F_j be the balanced cut onto the other two slots, tensored with the identity on position j and regrouped into H. Define
\[
K_o(X):(u_0,u_1,u_2)\mapsto(F_0u_0-F_1u_1,F_1u_1-F_2u_2),
\]
a 54×81 integer-linear pencil. On a nonzero simple tensor each image has dimension three and all three contain its common three-slot product. The difference map from the external direct sum of these images therefore has rank≤9−1=8. Matrix rank subadditivity and vanishing minors yield rank K_o(X)≤8r on complex border-rank≤r tensors (and on real border-rank≤r tensors).

For each exact signed residual input put A=K_o(R), L=K_o(S). The checker constructs the maps from their literal output and input indices; unimodular integer row and column operations using only swaps, signs, and integer multiples of another row/column convert A exactly to diag(I_24,0). The very same operations transform L. The checker then performs unit elimination on the lower right trailing L block; these operations preserve the constant block. For one deletion every sign profile has one omitted slot yielding 18 unit pivots in that trailing block (the counts are a permutation of 18,13,13,13). For two deletions, omit slot 1; all 16 profiles have 10 such unit pivots. The checks are repeated with an independent pivot order (row-first and reverse column-first), asserting exact constant identity/zero and selected unit-pivot rows and columns.

Choose the minor of the transformed pencil at its first 24 constant pivots and those h further unit derivative pivots, where h=18 or10. The last h rows are divisible by Q. After dividing them, the integer matrix is block lower triangular modulo Q with diagonal blocks I_24, I_h. Its determinant is 1 modulo Q, because the transformed Q²K_o(C) is still divisible by Q². Hence rank K_o(X)≥24+h, **42>40** for one deletion and **34>32** for two deletions. This contradiction completes both lower bounds. No assumption that a rank certificate is sufficient for CP rank is made.

## 4. Combined sharp conclusion

See `Uniform-Quartic.md` for the separate real four-term algebraic construction at energy four for every pair of distinct deleted words. Add back one pure coordinate to obtain the single-deletion real five-term construction. Statements 2 and3 establish the **least achievable energy is four** for rank≤5 after one deletion and rank≤4 after two deletions. Statement 1 isolates sharpness of attained ranks at budget four: any smaller-rank witness for a punctured target could add back missing coordinate terms and contradict full-target rank≥6 at the same energy. Thus at E=4 both punctured minima equal five and four for real/complex ordinary/border CP, for every Q≥2. The full-target upper bound Q²+4 remains only an upper bound beyond known special cases.

`verify_small_energy.py` regenerates all supports and both exact pivot orders. It depends only on Python's standard library. These are exact symbolic and finite arithmetic results, not end-to-end Lean proofs or human peer review.

**中文。** 三个所有整数模数的下界：完整目标能量≤4 时复边界秩≥6；单删能量≤3 时≥6；双删能量≤3 时≥5。第一个仅需三次矩阵割，15,120→450→0；单、双删支撑仅余八、二类，64、16 种符号分配均通过两种整数单位主元顺序排除。和闭式实四项构造合并，单删降到五项、双删降到四项所需最小能量恒为四。这是完整自包含的小型证书，不依赖大规模全目标能量 9 搜索。
