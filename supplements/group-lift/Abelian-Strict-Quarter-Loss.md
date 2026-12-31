# The open-orbit obstruction at equality in the three-mode lift bound

**JA20261201 and GPT · 30 December 2026.**
## 三个方向的提升界取等时：一个不能出现的切向量

**Status.** Independent written proof, dated 2026-12-30 (Beijing). No Lean verification or priority claim. No externally paid API. The equality argument in §3–6 is asymptotic; it supplies **no numerical precision cutoff**. It is separate from the quantitative first-order flattening bound in §1–2.

**Claim in brief.** Let \(G\) be any finite abelian group of order \(d\). For any fixed residual budget \(C\), and all sufficiently large integer grid sizes \(Q\), every admissible approximation to the multiplication table has **complex border rank strictly greater than \(3d/4\)**, hence at least \(\lfloor3d/4\rfloor+1\). When \(4\mid d\), the strict inequality needs genuine tensor equations, not just the three unfoldings. In particular both groups of order four have eventual minimum ordinary and complex border rank exactly four, without a smallness condition on the fixed \(C\).

**中文结论。** 对固定残差预算和任意充分大的整数格距参数，有限阿贝尔群的乘法表不能近似到复边界秩恰为群阶的四分之三。关键是：等号会迫使残差张量处在一个开轨道中；所有允许的一阶变化在同一个非零子空间的三重乘积上均为零，原张量却不为零。此处没有给出这个严格不等式的显式起点，也没有用 Lean 核验。

### 0. Exact model and notation

Let \(A=\mathbb Q[G]\), \(\lambda(a)=[e]a\), and let \(T(x,y,z)=\lambda(xyz)\). The tensor in the group basis is \(T_{i,j,k}=\mathbf1_{ijk=e}\); the usual convention \(ij=k\) differs by a permutation in the third slot. For an integer \(Q\ge2\), consider tensors \(L\) satisfying

\[
 QL\in\mathbb Z^{d\times d\times d},\qquad L=T+QB+E,\quad
 B\in\mathbb Z^{d\times d\times d},\quad \|QE\|_F\le C
\]

where \(C\ge0\) does not change with \(Q\). No bound on \(B\). Put \(D=QE\), \(X=QL=D+QT+Q^2B\); both are integral. The rank in the lower bound is complex border rank, defined by the reduced complex Zariski closure \(\Sigma_r\) of trilinear tensors of rank at most \(r\). The ordinary CP lower bound follows by inclusion. All support arguments in §§1–2 are **over \(\mathbb Q\)**; splitting over \(\mathbb C\) occurs only after the rational support conclusions are proved. The pairing \(\lambda(ab)\) is nondegenerate (the group basis pairs with its inverse).

### 1. Obtaining the three rational lift spaces

Suppose \(r<d\) and \(X\in\Sigma_r\). For mode \(i\), view \(D,T\) as contraction maps \(F_i,M_i:A\to(A\otimes A)^*\), with \(d^2\) rows and \(d\) columns in the group bases. Every \(M_i\) is injective; different columns have disjoint supports and norm \(\sqrt d\). Define
\[
 K_i=\ker F_i\cap M_i^{-1}(\operatorname {im} F_i).
\]
Then \(\dim_{\mathbb Q}K_i\ge k=d-r\) whenever \(Q>(C+\sqrt d)^d\). Here is a proof that allows unbounded \(B\), without reduction of any CP decomposition modulo a prime.

Write \(s=r+1,\ t=\operatorname{rank}F_i\), and suppress subscripts. All \(s\)-minors of \(F+QM+Q^2N\) vanish by the complex border-rank flattening condition. If \(t\ge s\), a nonzero \(s\)-minor of \(F\) has absolute value at most \(C^s<Q\), yet is zero modulo \(Q\), a contradiction. For \(t<s\) set \(a=\operatorname{rank}((M\bmod\operatorname{im}F)|_{\ker F})\). If \(t+a\ge s\), choose rational constant bases putting \(F\) into pivot form \(I_t\oplus0\). Choose all \(t\) pivot rows and columns and an invertible \((s-t)\)-minor in the bottom-right quotient block of \(M\). In that \(s\)-minor of \(F+zM\), the coefficient of \(z^{s-t}\) is nonzero. By multilinearity/Cauchy–Binet, this is a rational linear combination of the same coefficients of original minors; some original integral coefficient \(c\ne0\).

In that original minor of \(F+zM+z^2N\), all coefficients below \(s-t\) vanish: every term has more than \(t\) columns from \(F\). The degree \(s-t\) coefficient is still \(c\): any term at that degree involving \(N\) also has more than \(t\) such columns. Thus \(0=\det(X_{\rm minor})\) implies \(Q\mid c\) after division by \(Q^{s-t}\). But Hadamard on the original columns gives
\[
 |c|\le {s\choose t} C^t(\sqrt d)^{s-t} \le (C+\sqrt d)^s\le(C+\sqrt d)^d.
\]
This contradiction proves \(t+a\le r\) and \(\dim K=d-t-a\ge k\).

### 2. The double-lift bound

Choose rational linear lifts \(\alpha_i:K_i\to A\) with \(F_i\alpha_i=M_i|_{K_i}\). For \(i\ne j\), \(x\in K_i,\ y\in K_j\), contracting the \(i\)-th slot by \(\alpha_i x\) and the \(j\)-th by \(y\) gives \(\lambda(xy\,\cdot)=0\); hence \(xy=0\). Contracting by \(\alpha_i x,\alpha_j y\) instead and transferring from either slot yields
\[
 x\,\alpha_j y=(\alpha_i x)y.
\]
Indeed the two sides have the same pairing against every vector in the remaining slot. This uses commutativity of \(A\) and not symmetry of \(D\).

The rational algebra \(A\) is a finite product of fields: it is commutative and semisimple in characteristic zero (equivalently, embeds after extension of scalars as the split diagonal algebra on the complex characters). Let \(S_i\) denote the set of simple factors on which \(K_i\) has nonzero projection; the three sets are pairwise disjoint because each factor is a field. Let \(I_i\) be the corresponding ideals, of dimensions \(w_i\); let \(U\) be the ideal of all unassigned factors, of dimension \(u\). We have \(d=w_1+w_2+w_3+u\). In the second displayed identity the left side belongs to \(I_i\) and the right side to \(I_j\). Both vanish. Varying \(y\) kills all projections of \(\alpha_i x\) on \(S_j\); doing this for each \(j\ne i\) proves \(\alpha_i K_i\subset I_i\oplus U\). Moreover \(\alpha_i\) is injective and \(K_i\cap\alpha_i K_i=0\), since \(F_i\) kills \(K_i\) and \(F_i\alpha_i=M_i\) is injective there. Hence
\[
 w_i\ge k,\qquad w_i+u\ge 2k.
\]
Summing gives \(3k\le d-u,\;6k\le d+2u\), and thus \(4k\le d\). Only high-precision flattenings were needed for this non-strict inequality.

For context, if \(w',w''\) are the two largest degrees of the field factors, then \(2k\le d-w'-w''\): if neither large factor is in \(U\), use \(w_i+u\ge2k\) for a bin missing both; otherwise two bins miss both and each has weight \(\ge k\). If fewer than three factors exist, three disjoint nonempty bins are already impossible. Thus for cyclic prime powers \(p^a,\ a\ge2\), \(r\ge p^a-\lfloor p^{a-2}/2\rfloor\); in particular prime-square order has effective exact full rank, independently of the rest of this note. The field degrees are \(1,p-1,\ldots,(p-1)p^{a-1}\); removing the two largest leaves total \(p^{a-2}\). Full rank is attained by \(L=T\) via the complex Fourier decomposition. No sharpness assertion for higher prime powers.

### 3. An integral-grid tangent lemma

Assume toward contradiction that \(4k=d,\ k>0\), and unbounded integers \(Q\) admit \(X\in\Sigma_r\), \(r=3k\). Because \(D\) is an **integer** tensor of Frobenius norm \(\le C\), there are only finitely many possibilities. Take an unbounded subsequence with \(D\) fixed; \(B=B_Q\) may still vary without bound.

The rank-\(r\) parametrization maps \(3rd\) variables to the entries \(\sum_{\ell=1}^ra_{\ell i}b_{\ell j}c_{\ell k}\) with integer coefficients. Over \(\mathbb C\), the vanishing ideal of \(\Sigma_r\) is the kernel of substitution into this polynomial parametrization: vanishing on its image is equivalent to vanishing on its reduced closure. In each bounded degree, substitution is a linear map between finite-dimensional rational spaces of polynomial coefficients, whose kernel commutes with extension of scalars by rational Gaussian elimination. Therefore the complex ideal is linearly spanned by rational equations; clear denominators in each.

For each such integral polynomial \(P\), \(P(X)=0\) implies \(P(D)\equiv0\bmod Q\). Since \(D\) is fixed and \(Q\) unbounded, \(P(D)=0\), so \(D\in\Sigma_r\). The polynomial Taylor expansion modulo \(Q^2\) in the original lattice basis then gives
\[
 0=P(X)\equiv P(D)+Q\,dP_D(T)\pmod{Q^2}.
\]
Thus \(Q\mid dP_D(T)\) for an unbounded set of \(Q\); this fixed integer vanishes. This holds for all defining polynomials and proves \(T\in T_D\Sigma_r\) (the Zariski tangent space). No limit of \(B_Q\), and no differentiation of a CP decomposition, is involved.

### 4. What equality forces; the orientation of every block

In the inequalities of §2 equality \(d=4k\) forces \(u=k,\ w_i=k\) for each \(i\). In particular \(K_i=I_i\). The projection \(\alpha_i:K_i\to U\) modulo \(I_i\) is an isomorphism: if its \(U\)-part vanishes then \(\alpha_i x\in I_i=K_i\) so \(x=0\), and dimensions agree. Now extend scalars to \(\mathbb C\). The algebra splits as \(\mathbb C^d\) in the primitive idempotent basis \(e_s\), and \(I_1,I_2,I_3,U\) are disjoint sets of \(k\) axes, written \(S_1,S_2,S_3,U\) also for their spans in what follows. The three slots are copies of the same algebra. The weights \(\lambda(e_s)\) are nonzero (in fact \(1/d\)).

The only information about \(D\) assumed from now on is derived as follows. \(D\) kills \(S_i\) in its \(i\)-th slot. For \(v\in U\) in that slot choose \(x\in K_i\) whose lift has \(U\)-part \(v\). The \(S_i\)-part of the lift is killed, so the resulting bilinear form is exactly \(T(x,\cdot,\cdot)\): diagonal, supported on \(S_i\) in **both remaining slots**. Its diagonal coefficients are \(L_i v\) for some invertible \(k\times k\) matrix \(L_i\) (the inverse lift followed by the nonzero diagonal weights). In particular \(D\) vanishes whenever any two slots belong to \(U\).

Each slot may be quotiented by its killed \(S_i\). In the first slot write \(x=(x_2,x_3,v)\) in \(S_2\oplus S_3\oplus U\), and \(x'=(x_2,x_3)\). Put *row* groups of the second slot in order \(S_1,S_3,U\); put *column* groups of the third in order \(S_1,S_2,U\). With column-vector arguments in each space, the \(3k\times3k\) bilinear slice \(H(x)\) then has form
\[
 \begin{pmatrix}
  \operatorname{diag}(L_1v)+R_{11}(x') & R_{12}(x') & 0\\
  R_{31}(x') & R_{32}(x') & \operatorname{diag}(x_3)L_3\\
  0 & L_2^{\mathsf T}\operatorname{diag}(x_2) & 0
 \end{pmatrix}.
\]
The four arbitrary \(R\) are linear in \(x'\) and independent of \(v\). To verify orientation, a third-slot \(z\in U\) contributes \(y_3^{\mathsf T}\operatorname{diag}(x_3)L_3z\); a second-slot \(y\in U\) contributes \(y^{\mathsf T}L_2^{\mathsf T}\operatorname{diag}(x_2)z_2\). The first-slot \(v\in U\) contributes only the first diagonal block. All other \(U\)-blocks are zero.

The map \(x\mapsto H(x)\) is injective on the quotient: the last-row middle block detects \(x_2\), the middle-row last block detects \(x_3\), and then the first diagonal block detects \(v\). Up to a fixed nonzero scalar and sign, block expansion gives
\[
 \det H(x)=\Big(\prod_j x_{2j}\Big)\Big(\prod_j x_{3j}\Big)
 \det\big(\operatorname{diag}(L_1v)+R_{11}(x')\big).
\]
For example, the last block-row forces all middle columns, and the last block-column forces all middle rows; no off-diagonal \(R\) remains in the determinant.

### 5. The slice pencil rules out a singular point of the secant variety

We exhibit \(H_0=H(x^0)\) invertible and \(H_1=H(x^1)\) such that \(H_1H_0^{-1}\) has \(3k\) distinct complex eigenvalues. Set every coordinate of \(x_2^0,x_3^0\) equal to 1, and choose the \(2k\) coordinates of \(x_2^1,x_3^1\) mutually distinct. Choose \(k\) further scalars \(\lambda_j\) distinct from each other and from the first set. Set
\[
 L_1v^0=t(1,\ldots,1),\qquad L_1v^1=t(\lambda_1,\ldots,\lambda_k).
\]
For sufficiently large real \(t\), \(H_0\) is invertible by the determinant formula. In \(\det(H_1-zH_0)\) the first two factors have the prescribed \(2k\) simple roots. After division by \(t^k\), the last determinant converges coefficientwise to \(\prod_j(\lambda_j-z)\), because the \(R_{11}\) terms are independent of \(t\). The limiting full pencil has nonzero discriminant and leading coefficient, so for sufficiently large \(t\) the pencil has \(3k\) distinct roots. This is an auxiliary field argument, unrelated to \(Q\).

The reduced quotient tensor is in \(\Sigma_r\) for the \(r\times r\times r\) spaces: restrictions to complementary subspaces preserve the secant cone. With \(H_0\) fixed by its contracting vector \(x^0\), all matrices \(H(x)H_0^{-1}\) commute. Here are the details of this frequently useful implication. For an actual rank-at-most-\(r\) tensor whose chosen slice \(H_0\) is invertible, there are exactly \(r\) simple terms and their second and third lists are bases. Thus \(H(x)=Y\,\operatorname{diag}(\ell_a(x))\,Z^{\mathsf T}\), with \(Y,Z\) invertible and \(\ell_a(x^0)\ne0\). Its relative slices commute. Clear determinants by substituting \(\operatorname{adj}(H_0)\) for the inverse. The identities continue to the closure: this nonempty open set of the dense rank-at-most-\(r\) image is dense on the irreducible secant cone; equivalently one can take a limit of actual decompositions with the fixed slice staying invertible. Hence the identities hold at the given tensor. With \(\det H_0\ne0\), they give commutation.

Since \(H_1H_0^{-1}\) has simple spectrum, its commutant is diagonal in its eigenbasis. All relative slices are simultaneously diagonal there. Restoring \(H_0\) yields \(r\) independent second-slot forms, \(r\) independent third-slot forms and first-slot forms \(\ell_a\). The latter are independent as well, because \(x\mapsto H(x)\) is injective on the \(r\)-dimensional quotient, and conjugation/restriction to the diagonal identifies its image with an \(r\)-dimensional subspace in \(\mathbb C^r\). Pullback to the original \(d\)-dimensional slots preserves independence of all three lists. Consequently \(D\) is in the \(\mathrm{GL}_d(\mathbb C)^3\)-orbit of the embedded diagonal rank-\(r\) tensor \(\Delta_r=\sum_{a=1}^r e_a^*\otimes e_a^*\otimes e_a^*\).

### 6. Orbit tangent versus the target

The orbit \(\mathcal O\) of \(\Delta_r\) is dense and open in the reduced affine secant cone \(\Sigma_r\). Density follows because rank decompositions with each of the three factor lists independent form a dense open subset of the parametrizing affine space (\(r\le d\)); precisely their images are that orbit. For openness: an algebraic group orbit is locally closed, or use constructibility of the orbit image, which gives a nonempty open subset of its irreducible closure contained in the orbit; translates cover the orbit, so it is open in its closure. Over \(\mathbb C\), a linear algebraic group orbit is smooth and the orbit map has surjective differential onto its tangent (the stabilizer is smooth in characteristic zero). Thus the entire Zariski tangent to \(\Sigma_r\) at \(D\in\mathcal O\) consists of
\[
 (x,y,z)\longmapsto D(Px,y,z)+D(x,Ry,z)+D(x,y,Sz)
\]
for linear maps \(P,R,S\); an inverse/dual action only changes harmless signs. This concerns tangent directions in the **original** \(d\times d\times d\) ambient space, not merely in the quotient spaces.

Every such tangent form vanishes identically on \(U\times U\times U\) since each summand retains two arguments in \(U\). But \(U\ne0\) is a nonzero ideal in the split product algebra. For any one of its primitive idempotents \(e_s\), \(T(e_s,e_s,e_s)=\lambda(e_s)\ne0\). This contradicts \(T\in T_D\Sigma_r\) from §3. Hence \(4(d-r)=d\) is impossible for unbounded \(Q\). Combining with §2 proves the claim.

**Boundaries of the result.** The argument concerns three slots, a fixed dimension and budget, the grid condition, and integer \(B\). It does not apply to arbitrary approximation tensors without the grid or gap; it does not give an actual drop in rank, an optimal budget or first possible precision, a formal Lean theorem, or general exactness for cyclic prime powers of higher exponent. For \(C_2\times C_2\), specifically, the new equality exclusion removes \(r=3\) for arbitrary fixed \(C\); the split Fourier expansion with \(L=T\) gives the matching upper bound four.

