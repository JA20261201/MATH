# Quaternion multiplication: exact matched-grid minimum eight

**JA20261201 and GPT · 30 December 2026.**

**Research proof; 30 December 2026 (Beijing).** Not peer reviewed or Lean-formalized. This closes the 7-versus-8 gap left open in *Rational lifted kernels for matched-error group multiplication tensors*. It relies on a single singular Strassen slice equation, not enumeration of group-table perturbations.

## Theorem

Let $G=Q_8$ be the quaternion group (order $n=8$) with its eight group elements as the coordinate basis, and $T_{g,h,k}=[gh=k]$. For every integer $Q\ge2$, consider all complex tensors $A$ satisfying
\[
 QA\in\mathbb Z^{8\times8\times8},\qquad A=T+QB+E,\qquad
 B\in\mathbb Z^{8\times8\times8},\qquad \|QE\|_F\le8.
\]
There is no bound on $B$ and no symmetry condition. The minimum ordinary complex CP rank and the minimum complex border rank of such $A$ are both exactly **eight** whenever
\[
  Q > 2\cdot 8!\cdot 182^8
    =97078179396827815280640 .
\]
In particular $Q=2^q$ with $q\ge77$ suffices. The upper bound holds for every integer $Q\ge2$. The numerical cutoff here is deliberately conservative, not claimed optimal.

**中文结论。** 对八元四元数群乘法表，原研究的双误差模型（小误差 Frobenius 范数不超过 $8/Q$，整数修正不限制大小）在所有充分大的整数模数上，最低普通复张量秩和复边界秩均恰为 8。旧下界是 7。新证明用一条参考切片奇异的 Strassen 多项式，而不是大规模枚举。给出了充分但未优化的精度阈值；目前没有 Lean 形式化，也不宣称文献首创。

## 1. A uniform rank-eight upper witness

Let $H_0=\langle i\rangle\le Q_8$ be the cyclic subgroup of order four, with complementary coset $jH_0$. Write $P_g$ for the left-regular permutation matrix. Set
\[
 A_h=(I+QP_j)P_h,\qquad A_{jh}=Q^{-1}A_h \quad (h\in H_0).
\]
The ordinary, noncyclic group table uses slices $P_g$ (output rows, second-input columns). The high slices are $P_h+QP_{jh}$ and the low slices $P_{jh}+Q^{-1}P_h$. All entries meet the grid, the integer corrections are allowed, and $\|QE\|_F^2=4\cdot8=32$. The factor $I+QP_j$ is invertible since $P_j$ has finite order and $Q>1$. Removing it leaves the commuting, simultaneously diagonalizable matrices $P_h$ and their scalar multiples. Hence CP rank is at most eight. The slice $A_1$ is invertible, so even the border rank of this particular witness is eight.

## 2. The rational lift constraints

For the lower bound invert the third coordinate so $T_{g,h,k}=[ghk=1]$. Assume border rank at most seven. Put $D=QE\in\mathbb Z^{8\times8\times8}$, $X=QA=D+QT+Q^2B$. View contraction by $D,T$ in each slot $i$ as rational maps $F_i,M_i:\mathbb Q^8\to\mathbb Q^{64}$ and define
\[
 K_i=\ker F_i\cap M_i^{-1}(\operatorname{im}F_i).
\]
We recall the finite transfer proof for this specific rank. All eight-by-eight minors of every unfolding of $X$ vanish. Let $t=\operatorname{rank}F_i$. If $t=8$, a nonzero $8$-minor of $F_i$ is divisible by $Q$ (reduce the $X$-minor modulo $Q$), while its absolute value is at most $8^8<Q$, impossible. For $t<8$, the coefficient $c=[z^{8-t}]\det(F_i+zM_i)_{\rm minor}$ is divisible by $Q$. Indeed expanding the matching $X$-minor modulo $Q^{9-t}$ leaves exactly $Q^{8-t}c$: more than $t$ columns from $F_i$ are dependent, fewer use at least $9-t$ columns divisible by $Q$, and any $Q^2B$ column at the leading order contributes an extra $Q$.

For each such coefficient, transpose the contracted matrix before the column bound: every $M_i^{\mathsf T}$ column is a coordinate unit vector, and the sum of squared norms of any $t$ chosen $F_i^{\mathsf T}$ columns is at most $8^2$. Hadamard gives $|c|\le\binom8t(8/\sqrt t)^t\le9^8$ (for $t=0$ use 1). Thus $c=0$. All these coefficient vanishings persist under rational row and column base changes by Cauchy–Binet. Reduce $F_i$ to pivot block $I_t$ with all remaining entries zero. If the induced map $\ker F_i\to\operatorname{coker}F_i$ from $M_i$ were injective, some $(8-t)$-minor of the bottom-right $M_i$ block would be nonzero. Combining this minor with the $t$ identity pivots would give a nonzero coefficient $c$ in the transformed bases, contradiction. Therefore every $K_i$ is nonzero.

Choose rational linear lifts $\alpha_i:K_i\to\mathbb Q^8$ with $F_i\alpha_i=M_i|_{K_i}$. Such lifts exist by definition; $\alpha_i$ is injective and $\alpha_i(K_i)\cap K_i=0$ since $M_i$ is injective. In the rational group algebra $R=\mathbb Q[Q_8]$, the cyclic trilinear form is $\lambda(xyz)$, with $\lambda(a)=[1]a$. Its pairing $\lambda(ab)$ is nondegenerate. For successive slots cyclically, $x\in K_i,y\in K_{i+1}$,
\[
 xy=0,\qquad x\alpha_{i+1}(y)=\alpha_i(x)y.
\]
Indeed transfer one or both arguments to $D$ and pair against any remaining slot; in the first equation the remaining kernel kills $D$, and in the second the two resulting values of $D$ agree.

Here $R\simeq \mathbb H_{\mathbb Q}\times\mathbb Q^4$ is a rational direct product of division algebras. For a direct elementary verification take central element $s=-1$, with orthogonal central projectors $e_\pm=(1\pm s)/2$. The plus part is the split group algebra of $C_2^2$ with four sign characters; the minus part is the Hamilton algebra on $e_-,ie_-,je_-,ije_-$, a division algebra because its norm is the positive rational sum of four squares. Thus no two $K_i$ can project nontrivially to the same division factor, by $xy=0$. Also, if $S_i$ denotes the factors occupied by $K_i$, then $\alpha_iK_i$ occupies only $S_i$ and the unused factors: the two products in the second equality belong to disjoint factors, hence vanish, and a nonzero projection in a division factor is invertible.

There is one additional strict-budget constraint. No $K_i$ contains a vector with all eight group-basis coordinates nonzero. Otherwise $M_i x$ is nonzero on every one of its 64 entries (each is a coordinate of $x$). The lift equation makes every one of the corresponding 64 length-eight fibers of $D$ nonempty, while $F_i x=0$ prevents a singleton. Hence $D$ has squared norm at least $128>64$. As a vector space over $\mathbb Q$, any $K_i$ avoiding full-support vectors lies in one fixed group-coordinate hyperplane: otherwise the product of its eight nonzero coordinate linear forms is a nonzero polynomial, not identically zero. In particular a nonzero kernel supported on just one scalar component is impossible. Each such component is spanned by the dense $\pm1$ vector of its sign character.

At most one of the kernels occupies the quaternion component. Each of the other two must occupy at least two scalar components. There are exactly four scalar components, and all kernels are nonzero. Hence one kernel has precisely the quaternion support, and the other two have two scalar factors each, complementary, with no unused component. Rotate the slots cyclically so they are
\[
 I=\mathbb H_{\mathbb Q},\qquad J=\mathbb Q^2,\qquad K=\mathbb Q^2 .
\]
Here $I,J,K$ denote the corresponding ideals of $R$ and $K_i$ continue to denote contraction kernels. Pick any nonzero $x\in K_1$, $y\in K_2$, $z\in K_3$. For $y,z$ every nonzero vector must have both scalar components nonzero, by the dense-character argument. Thus $x,y,z$ are invertible **within their respective ideals**. Write $a=\alpha_1 x\in I$, $b=\alpha_2 y\in J$, $c=\alpha_3 z\in K$; these are nonzero.

## 3. The only tensor equation needed persists at the integral residual

For a tensor on arbitrary spaces with border rank at most seven, any compression to two seven-dimensional slots and any three slices $H_0,H_A,H_B$ satisfy
\[
           H_A\operatorname{adj}(H_0)H_B
              -H_B\operatorname{adj}(H_0)H_A=0. \tag{*}
\]
The reference matrix need **not** be invertible. On a rank-at-most-seven CP sum (padded to seven), the compressed slices are $Y D_v Z^{\mathsf T}$, where $D_v$ is diagonal and $Y,Z$ square. The adjugate product identity gives
\[
 H_A\operatorname{adj}(H_0)H_B
  =\det(Y)\det(Z)\,Y D_A\operatorname{adj}(D_0)D_B Z^{\mathsf T},
\]
which is unchanged on interchanging $A,B$, including singular $Y,Z,D_0$. Since this is a polynomial, it vanishes on the Zariski closure of rank-at-most-seven tensors. Each coordinate polynomial has degree eight and coefficient $\ell^1$ norm at most $2\cdot7^2\cdot6!< 2\cdot8!$ by expansion.

Take three formal $8\times8$ matrices of mutually independent indeterminates over $\mathbb Z$, and transform $D,T,X$ by evaluation on the three independently transformed arguments. Mark the transformed tensors with hats. Let $P$ be any coordinate of (*) using coordinate slices and compressions. Polynomial rank identities imply $P(\widehat X)=0$ as an **integer polynomial**. In the original group basis and under formal transformations, every entry of $\widehat D$ has coefficient $\ell^1$ norm at most $\|D\|_1\le8^{3/2}\cdot 8<182$. The coefficient norm of every entry of $\widehat T$ is at most $64$. Since $\widehat X\equiv\widehat D\pmod Q$, every coefficient of $P(\widehat D)$ is divisible by $Q$; submultiplicativity yields
\[
   \|P(\widehat D)\|_1\le 2\cdot8!\cdot182^8<Q.
\]
So $P(\widehat D)=0$. It follows that every instance of (*) holds **on $D$** under all complex linear transforms and seven-dimensional compressions, even though we never proved $D$ itself belongs to the entire rank-seven secant variety at this finite cutoff. This argument imposes no restrictions on components of $B$ or denominators of complex transforms.

## 4. Degeneration to three disjoint matrix stars

Restrict the three arguments of $D$ to the following specified rational subspaces, of dimensions $5,7,7$:
\[
 V_1=\mathbb Q a\oplus J\oplus K,\quad
 V_2=I\oplus\mathbb Q b\oplus K,\quad
 V_3=I\oplus J\oplus\mathbb Q c.
\]
Each displayed sum is direct because of disjoint ideal supports. The lift equalities imply, on all original arguments,
\[
 D(a,u,v)=\lambda(xuv),\quad
 D(u,b,v)=\lambda(uyv),\quad
 D(u,v,c)=\lambda(uvz).
\]
Thus if two special arguments among $a,b,c$ appear, $D=0$ (multiply distinct ideals and use the cyclic trace pairing). Scale the three special basis coordinates of the restricted trilinear tensor by multiplying $a,b,c$ in the arguments by the same factor $t^{-1}$, leaving other vectors unchanged, and multiply the entire tensor by $t$. For $t\ne0$ this is a scalar and modewise linear transformation of a restriction of $D$; every (*) identity therefore continues to hold. The two-special and three-special coefficients are zero; the one-special coefficients are constant in $t$, and the zero-special coefficients tend to zero. So the limit tensor $S$ has exactly the three corresponding matrix-star contributions. As a polynomial identity, (*) continues to hold on $S$.

Each star's nontrivial two-variable form is nondegenerate within its ideal: $\lambda$ pairs distinct ideals to zero and is globally nondegenerate; multiplication by $x,y,z$ is invertible within the respective ideals. Choose bases on the two copies of each ideal so these bilinear forms become identity matrices. Since the participating subspaces are disjoint, these changes of basis are independent. With the resulting coordinates, for first argument $(s,u,v)\in\mathbb C\oplus\mathbb C^2\oplus\mathbb C^2$ and second/third coordinates within $V_2,V_3$, the first-mode slices of $S$ are the following $7\times7$ matrices, rows grouped by $I(4),K(2),\mathbb C b(1)$ and columns by $I(4),J(2),\mathbb C c(1)$:
\[
             H(s,u,v)=\begin{pmatrix}
                          sI_4 &0&0\\
                          0 &0&v\\
                          0 &u^{\mathsf T}&0
                       \end{pmatrix}.
\]
The use of $u,v$ as independent variable vectors may absorb invertible identifications of $J,K$ in the first slot; no integrality of this auxiliary basis is needed.

## 5. A singular slice violates the necessary equation

Take two-coordinate column vectors $e_1=(1,0)^\mathsf T,e_2=(0,1)^\mathsf T$, and put
\[
 H_0=H(1,e_1,e_1),\qquad
 H_A=H(0,e_2,0),\qquad H_B=H(0,0,e_2).
\]
Index rows and columns from one to seven. The missing row of $H_0$ is row 6 (second $K$ axis), and its missing column is column 6 (second $J$ axis). All other rows and columns form a permutation matrix because the $4\times4$ block is the identity and the remaining two entries are at $(5,7),(7,5)$. Hence $\operatorname{adj}(H_0)=-E_{66}$. The elementary matrices $H_A=E_{76}$ and $H_B=E_{67}$ then give
\[
   H_A\operatorname{adj}(H_0)H_B=-E_{77},
   \qquad H_B\operatorname{adj}(H_0)H_A=0.
\]
This violates (*). We reached the violation by linear restrictions, basis changes and a slice degeneration of $D$, on which (*) was proved coefficientwise. Therefore the original $X$, and hence $A$, could not have complex border rank at most seven. Together with §1 this proves the theorem.

**Verification boundary.** The proof above supplies the universal mathematical argument; the accompanying tiny exact-integer checker tests the displayed slice matrices, the sufficient cutoff and the previous group witness. It is not a Lean kernel certificate. The value of the optimum for small moduli or other residual budgets is not determined. The strict budget in §2 is essential to this proof; it was not used in the upper construction.


**Evidence and prior-work scope.** The singular-slice identity is a known Strassen equation; see [Landsberg, *Secant varieties and the complexity of matrix multiplication*](https://rendiconti.dmi.units.it/volumi/54/011.pdf). We use it after arithmetic transfer and a rational division-algebra block degeneration, not as a proposed new secant equation. The [Lean subcertificate](LEAN-SUBCERTIFICATE.md) proves the explicit 7×7 determinant, all adjugate entries, the two products, capacity inequalities and numerical cutoff with the pinned Lean 4.37.1 kernel. The whole theorem remains a written proof. The companion `check_quaternion_exact_rank.py` replays the stated finite integer certificate, not every admissible lift.
