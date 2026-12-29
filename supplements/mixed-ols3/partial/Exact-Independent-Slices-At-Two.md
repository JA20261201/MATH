# Exact slice-by-slice barrier: 12 for d=2 and 4|Q

**Scope.** Fixed canonical ternary OLS3 \(T_{ij k l}=[k=i+j,\ l=2i+j]\), integer \(X=2T+R+2QB\), \(4\mid Q\). Choose *any* one of the four physical modes and denote the three fixed-value tensor slices by \(X_0,X_1,X_2\). Among tensors satisfying the **extra restriction**
\[
\sum_{k=0}^2 \underline{\operatorname{rank}}_\mathbb C X_k\le6,
\]
the minimum \(\sum R^2\) is exactly **12**; the same holds using ordinary slice ranks. The unrestricted global rank-six optimum is instead 9 at $Q=4$ (see [the six-product construction](Q4-Exact.md)). It excludes all methods of cost 8–11 based on allocating a total of six separate products among three independent slices, even with an uneven allocation.

**Proof.** Each slice of the target is, after independent relabeling of the other three modes, \(\Delta=\sum_{i=0}^2 e_i\otimes e_i\otimes e_i\): the three relevant codewords have three distinct levels in every other mode. For \(Y=2\Delta+G+2QD\), let \(r\) be its complex border rank. We prove
\[
\sum G^2\ge4(3-r)
\]
for \(r\le3\) (for larger \(r\), the inequality is automatic).

* **Rank at most 2 costs at least 4.** Suppose the cost were at most 3. Every nonzero residual would be a signed unit. For each of the three one-versus-two flattenings take the three-by-three minor selecting columns with the two indices equal; the target restricts to an identity. By the contact inequality of the [general note](Deep-Partial-Precision-Contact-Bound.md), for loss one and \(0<v_2(2)=1<v_2(Q)\), each of these three minors must contain at least two signed units, six incidences in all. A diagonal residual belongs to all three, an off-diagonal cell to at most one. Thus there are at least two diagonal residuals, and at most one off-diagonal residual. At least one minor consequently has no off-diagonal residual. There the unperturbed matrix \(2I+G'\) is diagonal, each entry one of \(1,2,3\). Every entry has 2-adic valuation at most 1, so \((2I+G')^{-1}(2Q)D'\) is zero modulo 2 in the local ring. Its integral perturbation \((2I+G')+(2Q)D'\) remains invertible, contradicting the cut rank bound.

* **Rank at most 1 costs at least 8.** If \(Y=0\) see the next case. Otherwise its border rank one implies it is an actual complex pure tensor: the cone of rank-one tensors is closed. Suppose the energy is at most 7. At any target diagonal whose tensor entry has 2-adic valuation \(\ge2\) (including zero), the residual is \(2\bmod4\), costing at least 4. There can be at most one such target; choose different labels \(i,j\) whose diagonal entries have valuations \(\alpha,\beta\in\{0,1\}\). For each way to partition the three indices into a singleton and its complement, the product of the complementary mixed entries, e.g. \(Y_{iij}Y_{jji}\), equals \(Y_{iii}Y_{jjj}\) by purity. These three pairs use six different off-diagonal cells. Every mixed entry is congruent to its residual modulo 8. If \(\alpha+\beta=0\), all six mixed entries are odd and the residuals at both target diagonals are odd, costing at least 8. If \(\alpha+\beta=1\), each pair has one odd entry and one of valuation one, costing at least \(1+4\) per pair. If \(\alpha+\beta=2\), one pair alone costs at least 8 (valuations \(1,1\)), or at least 17 (valuations \(0,2\), since a value of valuation two has residual magnitude at least 4). In every case the energy exceeds 7. No integrality assumption on the rank-one factors is needed; only integral entries and exact product identities are used.

* **Rank 0 costs at least 12.** If \(Y=0\), each of the three diagonal residuals is congruent to \(-2\bmod 2Q\), and so has magnitude at least two. This also covers the pure-tensor zero case above.

Summing the three slice inequalities gives cost at least \(4(9-\sum r_k)\ge12\). Delete one target word from each slice: use residual \(-2\) on those three cells, \(B=0\). Each resulting slice is the sum of two pure products and hence has rank at most two. In fact each has rank two by flattening, and the full tensor itself has ordinary and border rank exactly six by the surviving balanced-cut diagonal. This attains the claimed restricted minimum.

**Consequence.** At \(d=2,\ 4\mid Q\), if a genuine global rank-at-most-six solution with energy strictly less than 12 exists, then the sum of the three border ranks of its fixed-coordinate slices must exceed six along **each** of the four axes. The unrestricted optimum at $Q=4$ is exactly 9, not 12. A separate four-bit census yields unrestricted equality 12 when $8\mid Q$. Written argument, not a Lean proof. No novelty claim.

