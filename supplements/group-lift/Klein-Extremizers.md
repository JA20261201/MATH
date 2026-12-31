# Classifying the optimal Klein four residuals: a 3-bit truth table and two different tensor ranks

**JA20261201 and GPT · 30 December 2026.**
## 最优残差共有 49,152 个；同样的三个展开秩可以对应真秩 4 或 5

**Status:** written, not Lean-verified or peer reviewed. The classification uses the explicit \(Q\ge251\) lower-bound threshold of `Klein-Sharp-Grid.md`. The projection witnesses for prescribed residuals exist for **every** integer \(Q\ge2\); this does not say the minimum has already stabilized for every small \(Q\). The rank-five lower bound below is for the **one indicated family**, not all minimizers. Counts concern distinct labeled integral **residual tensors** \(D\), not tensors \(X\), group-automorphism orbits, or choices of lifts.

### 1. Statement and parametrization

Let \(G=(\mathbb Z/2)^2\), \(T_{abc}=[a+b+c=0]\) in the labeled group basis. Put \(X=D+QT+Q^2B\) with \(X,D,B\) integral. Optimize \(\|D\|_F^2\) subject to each unfolding rank of \(X\) being at most 3. For \(Q\ge251\) the minimum is 64, and the entire set of achieving \(D\)'s is independent of \(Q\), of cardinality
\[
 4!\cdot2^3\cdot2^{2^3}=49,152.
\]

Here is a bijection. Choose an ordered assignment of the four canonical group characters \((c_1,c_2,c_3,u)\) (canonical means character value at the identity is \(+1\); no projective sign choices). Choose \(\varepsilon_i\in\{-1,1\}\). Write
\[
 P=\frac12\left(\varepsilon_1u\otimes c_1\otimes c_1+
 \varepsilon_2c_2\otimes u\otimes c_2+
 \varepsilon_3c_3\otimes c_3\otimes u\right),\qquad D=P+R.
\]
In the residual complement \(R\) the allowed Fourier characters in each slot are the two in \(\{c_1,c_2,c_3\}\setminus\{c_i\}\). Fix an ordering of these two (for example, their increasing **subscripts**). Call the first \(b_i\) and call the product of the two \(\eta_i\), a nontrivial sign character. For an arbitrary truth table \(f:\{-1,+1\}^3\to\{-1,+1\}\), set
\[
 2R(g,h,l)=b_1(g)b_2(h)b_3(l)\,
 f\big(\eta_1(g),\eta_2(h),\eta_3(l)\big).
\]
This formula works whether the unassigned \(u\) is the trivial character or not.

**Necessity.** For an equality residual of energy 64 there is a minor precision detail: the transfer proof must cover \(\|D\|_F^2=64\), not only \(\le63\) used in the energy lower bound. For all \(Q\ge257\), the mixed column bound in `Klein-Sharp-Grid.md` immediately covers \(C=8\), with maximum coefficient bound 256. Section 2 proves the required transfers also at the boundary grids, without assuming that \(D\) already has rank-three unfoldings. The lift spaces therefore give distinct singleton support axes \(c_i\) and the one unused \(u\). The equations \(D_i c_i=0,\ D_i u=m_i c_i^{\otimes2}\) have nonzero even \(m_i\). Equality in the energy argument forces every \(m_i=2\varepsilon_i\). Subtracting precisely the three forced Fourier terms gives a complement orthogonal to \(P\), with squared norm \(64-48=16\). Every complement entry lies in \(\mathbb Z+\tfrac12\), so all 64 entries must have absolute value exactly \(1/2\). No Fourier component of \(R\) has \(c_i\) or \(u\) in slot \(i\). The rational span of the two allowed characters is \(b_i\operatorname{span}\{1,\eta_i\}\). Therefore \(2R\) is the displayed carrier times a function of the three \(\eta_i\) only, and the signs force it to be a truth table.

**Sufficiency, including arbitrary small grids.** Conversely any displayed \(D\) is integral because each original coordinate is one half of a sum of four signs. All its complement entries are \(\pm 1/2\). Boolean functions of these three signs expand rationally in their eight product characters, so \(R\) is indeed in the allowed complement, orthogonal to \(P\), with \(\|D\|_F^2=64\). We have exactly \(D_i c_i=0,\ D_i u=2\varepsilon_i c_i^{\otimes2},\ T_i c_i=c_i^{\otimes2}\). The integral vector \(\alpha_i=(u-c_i)/(2\varepsilon_i)\) thus satisfies \(D_i\alpha_i=T_i c_i\). For \(Q\ge2\), take \(z_i=c_i-Q\alpha_i\). Because every canonical character equals 1 at the group identity, \(\alpha_i(0)=0,\ z_i(0)=1\). This is stronger than merely saying \(z_i\) is primitive: \(P_i(v)=v-z_i v(0)\) is an explicit **integer** projection to the coordinate hyperplane \(v(0)=0\). For \(S=D+QT\), \(S_i z_i=-Q^2 T_i\alpha_i\) is divisible entrywise by \(Q^2\). Telescoping the substitution \(X=S(P_1\,\cdot,P_2\,\cdot,P_3\,\cdot)\) gives \(X\equiv S\bmod Q^2\) and all three unfoldings have rank at most 3. This proves simultaneous feasibility for every one of the listed residuals on every integer grid, with no coprimality assumption and no denominators in \(B\) or the projections.

**Uniqueness of the parametrization.** In fact \(\ker D_i=\langle c_i\rangle\). For \(D_i v=0\), contract by \(u\) in either other slot \(j\): \(2\varepsilon_j\langle c_j,v\rangle c_j=0\). Thus the two other \(c_j\)-components of \(v\) vanish. Of the two remaining directions \(c_i,u\), only the first is killed by \(D_i\). The three kernels, with the slots already labeled, recover the three canonical characters uniquely, hence also \(u\); none of the 24 assignments is duplicated. The numbers \(m_i\) then recover the signs. Finally the three independent slots realize all eight possible \(\eta\)-value tuples, because each \(\eta_i\) is nontrivial. With the fixed carrier convention the 256 truth tables are all distinct. No quotient by permutation of physical labels or normalization of characters is being taken.

### 2. Finite threshold for the equality classification (with the exact budget)

We record the minor refinement needed to pass from excluding energies \(<64\) to classifying energy \(64\). In the leading-coefficient transfer, \(s=4\). For \(t\le2\) the Hadamard / Maclaurin bounds remain at most \(6(8/2)^2=96\). If \(t=3\), the relevant coefficient is
\(\operatorname{tr}(\operatorname{adj}(F)M)\), where \(F\) is a \(4\times4\) minor of a residual unfolding of total rank three and \(M\) is the corresponding target. The restricted \(F\) has rank at most three. Its adjugate has rank at most one and largest singular value at most \((8/\sqrt3)^3\) (product of the three largest singular values, bounded by their squares' average). Since \(M\) has exactly four 1's, \(\|M\|_{\mathrm{op}}\le2\). Thus
\[
 |\operatorname{tr}(\operatorname{adj}(F)M)|\le2(8/\sqrt3)^3<198.
\]
If an integral residual unfolding \(F_i\) has rank four, take an invertible \(4\times4\) restriction \(F\) on a set of four group-pair rows. Every \(4\)-minor of the corresponding unfolding of \(X\) vanishes, so \(Q\mid\det F\). In particular \(|\det F|\ge Q\ge251\). If even **one** squared unit of the total budget 64 lies outside those four rows, then \(\|F\|_F^2\le63\) and \(|\det F|\le(63/4)^2<249\) by AM–GM on its four singular values. Therefore \(D_i\) is zero on all rows outside these four. Each such outside row of \(X_i\), after division by \(Q\), is integral and equals its target row modulo \(Q\); every target row is a single coordinate unit vector. If every one of the four coordinate symbols occurs outside, choose four such rows, one per symbol. Their rescaled determinant is \(1\) up to sign modulo \(Q\), contradicting the unfolding rank bound. Otherwise exactly one symbol \(g\) is missing outside: that symbol occurs four times in the group table, all on the four selected rows. The other three symbols each have an outside row. In the selected invertible \(F\), choose a row having a nonzero \(g\)-coordinate. Its \(X_i\) row equals that \(D_i\) row modulo \(Q\) and its indicated \(D_i\) entry has absolute value \(\le8<Q\). This row and the three rescaled outside unit rows have a nonzero determinant modulo \(Q\), another contradiction. The mixed-coefficient and full-rank alternatives are now exhausted, proving the required lifts. These refinements actually cover \(Q\ge249\), but the headline retains \(251\) to agree with the standalone energy note.

### 3. Equal energy and the same matrix ranks, but ordinary/border rank 4 versus 5

Use now \(c_1,c_2,c_3\) equal to the bit characters \(1,2,3\), \(u=1\) the trivial character, and all three signs \(-1\). One choice of \(R\) is \(-c_2\otimes c_1\otimes c_1/2\). The earlier note proves that its projected \(X\) has unfolding ranks \(3,3,3\), ordinary and complex border rank both 4, for **all** \(Q\ge2\).

Change only the free term to
\[
 R'=-\tfrac12 c_2\otimes c_3\otimes c_1.
\]
The same projections work; the norm is still 64. The ordinary rank is at most five: the three terms of \(P\) are absorbed into the corresponding three Fourier terms of \(QT=(Q/4)(c_1^{\otimes3}+c_2^{\otimes3}+c_3^{\otimes3}+u^{\otimes3})\), by changing one factor in each. This leaves the fourth Fourier term and the independent rank-one \(R'\). Composing with \(P_i\) cannot increase rank.

As in the earlier note, the core on the coordinate hyperplane \(v(0)=0\) is a restriction and a linear source for \(X\); removing the projections on this core does not change ordinary or border rank. Ignoring a simultaneous minus sign, its first-mode slice matrices, in physical group-basis indices \(1,2,3\) and parameter \(t=-Q\), are
\[
 M_1=\begin{pmatrix}2&-1&1\\1&0&t\\0&t-1&-1\end{pmatrix},\quad
 M_2=\begin{pmatrix}0&1&t+1\\-1&2&0\\t&-1&1\end{pmatrix},\quad
 M_3=\begin{pmatrix}-1&t&0\\t-2&1&-1\\1&0&2\end{pmatrix}.
\]
Direct expansion gives
\[
 \det M_2=-(2t^2+t-2),\qquad
 \det(M_1\operatorname{adj}(M_2)M_3-M_3\operatorname{adj}(M_2)M_1)
 =-2t^5(t-2)^3(2t^2+t-2).
\]
Both are nonzero for \(t=-Q\le-2\). The relative commutator therefore has rank 3. The commutator inequality with \(n=3\) gives \(R\ge3+\lceil3/2\rceil=5\) for **complex border rank**; the five-term upper bound gives equality also for ordinary rank. Invertibility and noncommutation give all three unfolding ranks 3. Thus for every grid the two displayed residuals are both feasible of equal energy; at \(Q\ge251\) both have minimum energy and yet one output has rank 4 while the other has rank 5, worse than the original table. Nothing here asserts that all lifts of either residual have these same ranks.

If \(J\) is a finite abelian group of order \(h\), tensor the specific rank-five witness with its exact group tensor. Fourier splitting gives \(h\) independent copies of the 3-dimensional core and a relative commutator of rank \(3h\). The new tensor has ordinary rank \(\le5h\), complex border rank \(\ge3h+\lceil3h/2\rceil\), and all unfolding ranks exactly \(3h\). It therefore has genuine rank larger than the original order \(4h\), even though the corresponding cost \(C=8h\) is the same as the rank-\(4h\) construction in the earlier note. No claim that this budget is optimal on the amplified groups.

**Companion verification:** `python3 check_klein_extremizers.py`; it independently enumerates the physical tensors for every ordered assignment, sign triple and Boolean truth table, proves that the computed list has 49,152 *distinct* byte encodings, checks their norms, integrality and all 4,718,592 raw contraction identities \(D_i c_i=0,\ D_i\alpha_i=T_i c_i\) that suffice for feasibility on every integer grid, and recomputes the second core and its determinant certificate. This finite check corroborates but does not replace the classification proof.

