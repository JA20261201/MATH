# A sharp matched-grid flattening threshold for the Klein four table

**JA20261201 and GPT · 30 December 2026.**
## 克莱因四元群：三个展开同时降秩的最小能量正好是 64

**Status:** written proof, not Lean-verified; no priority claim. The finite checker is only a regression test for the displayed formulas. The tensor-level lower bound uses the elementary commutator inequality proved below, not an assumption about direct-sum additivity.

**Exact conclusion.** For \(G=(\mathbb Z/2)^2\) and every integer \(Q\ge251\), the least squared matched residual \(\|QE\|_F^2\) among approximations with **all three unfolding ranks at most 3** is exactly \(64\). The minimizing construction already exists for **every \(Q\ge2\)**, including all dyadic grids, and has ordinary and complex border rank exactly 4. For every finite abelian \(H\), the same construction on \(G\times H\), of order \(d=4|H|\), has residual \(C=2d\), all three unfolding ranks \(3d/4\), but true ordinary and complex border rank **exactly \(d\)**. No minimal-budget claim for \(H\ne\{e\}\).

This is a sharp separation for a matrix relaxation, not a new CP rank-drop construction. The standard smaller budget \(C=d\) is below the Klein four threshold. The explicit cutoff \(Q\ge251\) (including every dyadic exponent \(q\ge8\)) is sufficient, not asserted optimal.

### 1. Conventions

In the group basis let \(T_{i,j,l}=[i+j+l=0]\). An admissible \(L\) satisfies \(QL\) integral and \(L=T+QB+E\), \(B\) integral; equivalently \(X=QL=D+QT+Q^2B\) is integral with residual \(D=QE\) integral. \(B\) has no size bound. A contraction map in slot \(i\) is denoted \(D_i\). Identify the group basis and its coordinate dual using the standard dot product for contractions. For \(G=(\mathbb Z/2)^2\) order the group elements by the two-bit integers \(0,1,2,3\), use the three nontrivial characters \(\chi_i(x)=(-1)^{\operatorname{popcount}(i\mathbin{\&}x)}\) for \(i=1,2,3\) and the trivial character \(\chi_4=1\). Then
\[
 4T=\sum_{i=1}^4 \chi_i^{\otimes3},\qquad
 \langle\chi_i,\chi_j\rangle=4\delta_{ij},\qquad T_i\chi_j=\chi_j\otimes\chi_j.
\]
The last two formulas hold for any relabeling of these four characters.

### 2. Minimum-energy lower bound

We recall the exact input from §§1–2 of *The open-orbit obstruction at equality in the three-mode lift bound* (`Abelian-Strict-Quarter-Loss.md`). For \(\|D\|_F\le C,\ Q>(C+\sqrt d)^d\) and all unfolding ranks \(\le r\), the rational space \(K_i=\ker D_i\cap T_i^{-1}(\operatorname{im}D_i)\) has dimension at least \(k=d-r\). There are rational lifts \(D_i\alpha_i=T_i\) on \(K_i\). The sets \(S_i\) of rational field components supporting \(K_i\) are disjoint. If \(U\) is the set of unused components, then \(\alpha_i K_i\subset I_{S_i}\oplus I_U\), \(K_i\cap\alpha_i K_i=0\), and hence
\[
 \dim I_{S_i}\ge k,\qquad \dim I_{S_i}+\dim I_U\ge 2k .
\]
These are pure flattening implications; no CP hypothesis is needed.

For the Klein four group the four rational field components are precisely its character axes. Take \(r=3,k=1\). Three disjoint nonempty sets \(S_i\) consume at least three axes. They cannot consume all four: then at least two of them would be singletons but \(U=0\), contradicting the second inequality. After relabeling, \(K_i=\langle\chi_i\rangle\), \(U=\langle\chi_4\rangle\) (here \(\chi_4\) need not be the trivial character). The lift of \(\chi_i\) is a rational combination of \(\chi_i,\chi_4\), with nonzero \(\chi_4\) coefficient. Thus
\[
 D_i\chi_i=0,\qquad D_i\chi_4=m_i\chi_i\otimes\chi_i,\qquad m_i\ne0.
\]
The \(m_i\) are integers because \(D\) is integral and each character is a sign. Moreover \(m_i\) is even: in the group basis the integer vectors \(\chi_i,\chi_4\) are congruent modulo 2.

Expand \(D\) in the orthogonal tensor-character basis. The three required, distinct Fourier terms are
\[
 P=\tfrac14(m_1\chi_4\otimes\chi_1\otimes\chi_1+
            m_2\chi_2\otimes\chi_4\otimes\chi_2+
            m_3\chi_3\otimes\chi_3\otimes\chi_4).
\]
Indeed contraction with \(\chi_4\) in each of the indicated slots determines that entire Fourier slice, and summands in the other two slots have zero contraction there. Every tensor character has squared norm \(4^3=64\). Thus \(R=D-P\) is orthogonal to \(P\), with \(\|P\|_F^2=4\sum_i m_i^2\). If one \(|m_i|\ge4\), this costs at least \(4(16+4+4)=96\). Otherwise \(|m_i|=2\) for all three: in every one of the 64 **original group-basis** entries, \(P\) is the sum of three numbers \(\pm1/2\), hence is a half-integer and not an integer. Because \(D\) is integral, each \(R\) entry has absolute value at least \(1/2\), giving \(\|R\|_F^2\ge16\) and \(\|D\|_F^2\ge48+16=64\). The unrevised general lift bound already excludes all cheaper candidates for \(Q>(8+2)^4\). Here the specialized bound \(Q\ge251\) suffices. Indeed a cheaper integer residual has \(\|D\|_F^2\le63\). An unfolding minor of size \(s=r+1=4\) uses *all* four columns and four chosen group-pair rows of the target, each of which has exactly one 1. Its restricted target matrix \(M\) has Frobenius norm 2. For the corresponding residual minor matrix \(F\), let \(a_j,b_j\) be the column norms of \(F,M\). In the lift proof the potential nonzero coefficient with \(t\) columns of \(F\) and \(4-t\) columns of \(M\) satisfies, by Hadamard and Cauchy–Schwarz over \(t\)-subsets,
\[
 |c|\le\sum_{|S|=t}\prod_{j\in S}a_j\prod_{j\notin S}b_j
 \le \sqrt{e_t(a_1^2,\dots,a_4^2)e_{4-t}(b_1^2,\dots,b_4^2)}
 \le {4\choose t}(\sqrt{63}/2)^t.
\]
Here \(e_j\) are elementary symmetric polynomials and the final step is Maclaurin's inequality applied twice; \(\sum a_j^2\le63,\sum b_j^2=4\). The largest right side over \(t=0,\dots,4\) is \(\sqrt{63^3}/2<251\) at \(t=3\) (at \(t=4\) it is \(63^2/16\)). This also covers the constant determinant case \(t=4\). A nonzero integer \(c\) thus cannot be divisible by \(Q\ge251\), proving the needed three rational lifts at that threshold. The rest of the lower bound uses actual lattice integrality of the residual; a continuous component packing alone would miss 16 units of energy.

### 3. Matching witness: integral projections on every grid

Use the explicit labeling of §1 and write \(abc\) for \(a\otimes b\otimes c\) in this paragraph. Define
\[
 D=-\tfrac12(\chi_4\chi_1\chi_1+\chi_2\chi_4\chi_2+
                 \chi_3\chi_3\chi_4+\chi_2\chi_1\chi_1).
\]
The sum of four signs in every entry is even, hence \(D\) is integral. Its four constituent tensor characters are distinct and orthogonal, so \(\|D\|_F^2=64\). Moreover \(D_i\chi_i=0\), \(D_i\chi_4=-2\chi_i^{\otimes2}\). For \(i=1,2,3\) the vector \(\alpha_i=(\chi_i-\chi_4)/2\) is integral and satisfies \(D_i\alpha_i=T_i\chi_i\).

For any integer \(Q\ge2\), set \(z_i=\chi_i-Q\alpha_i\). Its coordinate at the identity is \(z_i(0)=1\). Define the integer projection \(P_i(v)=v-z_i\,v(0)\), killing \(z_i\) and with image \(H_0=\{v:v(0)=0\}\). Put
\[
 S=D+QT,\qquad X(x,y,z)=S(P_1x,P_2y,P_3z).
\]
For each \(i\), \(S_i z_i=-Q^2T_i\alpha_i\) entrywise. In a telescoping expansion of \(X-S\), each summand contracts \(S\) with such a \(z_i\), the other inputs being integral on basis vectors. Consequently \(X-S\) is divisible entrywise by \(Q^2\); \(B=(X-D-QT)/Q^2\) is an integer tensor. Set \(L=X/Q,\ E=D/Q\). This proves admissibility without inverting the group order modulo \(Q\).

The following four-term expression proves ordinary CP rank \(\le4\) for \(S\), hence for \(X\):
\[
 \big(\tfrac Q4\chi_1-\tfrac12(\chi_4+\chi_2)\big)\chi_1\chi_1+
 \chi_2\big(\tfrac Q4\chi_2-\tfrac12\chi_4\big)\chi_2+
 \chi_3\chi_3\big(\tfrac Q4\chi_3-\tfrac12\chi_4\big)+
 \tfrac Q4\chi_4\chi_4\chi_4 .
\]
These rational coefficients give a CP bound; integrality of \(X\) was already proved separately.

### 4. Exact rank at all \(Q\ge2\)

Because all projections are the identity on \(H_0\), the restriction \(S|_{H_0^3}\) is both a restriction of \(X\) and a core from which \(X\) is recovered by three linear maps. Its ordinary, border, and unfolding ranks equal those of \(X\). Use the physical group basis \(1,2,3\) in \(H_0\). Up to a simultaneous minus sign, its three first-mode slices at \(t=-Q\) are
\[
 M_1=\begin{pmatrix}2&-1&1\\0&1&t-1\\1&t-2&0\end{pmatrix},\quad
 M_2=\begin{pmatrix}0&1&t+1\\0&1&1\\t-1&0&0\end{pmatrix},\quad
 M_3=\begin{pmatrix}-1&t&0\\t-1&0&0\\0&1&1\end{pmatrix}.
\]
In particular \(\det M_2=-t(t-1)\ne0\). For \(W=M_1\operatorname{adj}(M_2)M_3-M_3\operatorname{adj}(M_2)M_1\), direct multiplication gives
\[
 W=t^2(t-2)\begin{pmatrix}
 1&1&t+1\\0&0&0\\-(t-1)&1&1
 \end{pmatrix}.
\]
The rows \(1,3\), columns \(1,2\) minor is \(t^5(t-2)^2\ne0\). Thus \(W\) has rank exactly 2. Since \(M_2\) is invertible, the relative commutator \([M_1M_2^{-1},M_3M_2^{-1}]\) has the same rank (right-multiply \(W\) by \(M_2^{-1}\) and divide by \(\det M_2\)). Two of the unfolding ranks are 3 by the invertible slice. The first is also 3: if \(M_1,M_2,M_3\) were dependent, their relative span would have dimension at most two including \(I\), so all relative slices would commute.

For completeness, if an \(n\)-square-slice tensor has invertible reference \(H\), its relative commutator rank is at most \(2(R-n)\) when its complex border rank is \(R\). For an actual \(R'\le R\) term decomposition and generic reference with nonzero values on all first factors, normalize \(I=YZ,\ H_jH^{-1}=Y D_jZ\), where \(Y,Z\) have inner dimension \(R'\) and \(D_j\) are diagonal. Then \(P=ZY\) is an idempotent of rank \(n\). The commutator is \(Y(D_1(P-I)D_2-D_2(P-I)D_1)Z\), of rank at most \(2(R'-n)\). Clearing denominators and taking Zariski closure extends the rank bound to all invertible references and complex border rank. Here \(n=3\) and the commutator rank is 2, forcing border rank at least 4. The four-term upper bound proves equality.

### 5. Amplification with no appeal to border-rank additivity

Let \(J\) be any finite abelian group of order \(h\). After grouping matching slots, \(T_{G\times J}=T_G\otimes T_J\). Use the witness \(X_G\otimes T_J\), \(D_G\otimes T_J\) and \(B_G\otimes T_J\); integrality and the congruence survive exactly. The group tensor \(T_J\) has \(h^2\) entries equal to one, so the residual norm is \(8h=2d\). Fourier coordinates over \(\mathbb C\) split \(T_J\) into \(h\) independent diagonal atoms with nonzero weights, hence the tensor is equivalent to an \(h\)-fold direct sum of the preceding compressed core. Sum the respective reference and test vectors across first-mode blocks (absorb the nonzero Fourier weights by a first-slot rescaling). The relative commutator becomes block diagonal of rank \(2h\) with an invertible \(3h\)-square reference. Thus the border-rank lower bound is \(3h+(2h)/2=4h=d\); the displayed four-term construction times the \(h\)-term Fourier expression gives ordinary rank \(\le4h\). All three unfolding ranks are \(3h\), since independent blocks add ordinary **matrix** rank. This proves the claimed tensor ranks without presuming direct-sum additivity in general.

**Perspective.** The cyclic group of order four has only three rational simple factors of degrees \(1,1,2\); three nonempty disjoint lift bins would exhaust them and one required double lift in a one-dimensional factor is impossible. Thus all three unfoldings cannot be reduced for that group at any fixed residual budget at sufficiently large precision. The Klein group of the same order *can* reduce them simultaneously, at exactly the cost above, while this need not decrease the true tensor rank. The separate open-orbit obstruction proves eventual true minimum 4 over all matched approximations to the Klein group for each fixed budget; the explicit witness above has that rank for every grid, even small ones.

**Check:** `python3 check_klein_sharp_grid.py` verifies representative odd, even non-dyadic, and dyadic \(Q\) from raw group coordinates. It checks integrality, residual energy, projection, exact four-term decomposition before projection, the three core slices, and the commutator polynomial values. Finite checks do not replace the proof of the general threshold.



See [the extremizer classification](Klein-Extremizers.md) for the complete labeled equality residuals and a second construction of true rank five at the same optimal matrix energy. Both notes are independently reviewed written mathematics, not end-to-end Lean.
