# The support of a critical rank drop

Research note, 29 December 2026 UTC. Frozen input **JA20261201/MATH** at **8746506d010388153fc7d880f8e5310f402e0250**. All proofs in this note are written arguments. See the verification ledger for the precise scope of the companion Lean certificates.

## 1. Setting and statement

Let $D=r+1\ge3$, $T=\sum_{i=0}^{r}d_i e_i^{\otimes3}$ with fixed nonzero rational $d_i$, $Q\to+\infty$ and $t=Q^{1/r}$. Suppose

$$
 A=T+QB+E,\quad B\in\mathbb Z^{D\times D\times D},\quad
 \|B\|_\infty=O(t),\qquad \|E\|_\infty=O(1/t).
$$

The real tensor $A$ is symmetric in the first two slots and has complex border CP rank at most $r$. The correction $B$ is automatically symmetric in those slots for large $Q$, since its integral antisymmetric part is $O(1/(Qt))$. No grid on $A$ is imposed in this note. A rank assertion over $\mathbb R$ is labeled separately.

Take any fixed subsequence of the critical flags described in §2. Let $h=\lim v_t/Q$ be its rational nonzero limiting direction and $k=|\operatorname{supp}h|$. The following conclusions hold after the stated extractions.

1. **Only $k=1,r,D$ are possible.** Each size occurs without a grid on $A$. For $k\ge2$ all the relative input matrices commute, even for proper support. They lie in one regular nilpotent algebra $\mathbb Q[X]/(X^D)$ with a common rational cyclic vector. If $k=r$, the active coordinate space is exactly the maximal ideal of this algebra.
2. **The complex border rank is attained.** For $k\ge2$ the normalized multiplication matrix in §5 eventually has simple spectrum, with a nonreal pair. Thus the actual complex rank is exactly $r$ and real border rank exceeds $r$. For $k=1$ the actual real rank is $r$. Consequently for any sequence in the setting above, the complex border and ordinary ranks are both $r$ for all sufficiently late terms. This conclusion uses subsequence extraction on any purported infinite exceptional set.
3. **Pairwise commutation fails for $k=1$**, even at real CP rank $r$ and with $QA$ integral. See the [four-dimensional example](04-Examples.md). The smaller grid $P\asymp t^2$ changes the answer. See [grid rigidity](03-Grid.md).

The statements concern a single diagonal block at the critical height and error. There is no claim about blocks of higher corank or an unrestricted nonsymmetric tensor problem.

## 2. Audit of the fixed input

The ingredients used here are [Critical-Dense-Normal-Form](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/unscaled-rank-saving/Critical-Dense-Normal-Form.md), [Critical-Cofactor-Certificate](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/unscaled-rank-saving/Critical-Cofactor-Certificate.md), [Inverse-Orbit-Cyclic-Certificate](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/unscaled-rank-saving/Inverse-Orbit-Cyclic-Certificate.md) and the [three-slot argument](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/unscaled-rank-saving/Critical-Symmetry-Breaking.md). Cycle 18–20 tensor results on orthogonal arrays use a different target and different budgets. They do not supply a commutation theorem in this setting.

Here is a check of the dependencies. Rank at most $r$ in the first unfolding gives a real unit kernel vector $u$. For the first unfolding $F$ of $B$, and its off-diagonal row submatrix $R$, we get $Fu=O(1/Q)$ and $Ru=O(1/(Qt))$. Choose $|u_i|\ge D^{-1/2}$. Appending the $ii$ row to $R$ gives full column rank. Indeed a kernel vector $w$ of that stack has $|w_i|=O(\|w\|/t)$ by contraction in the other input. If the stack had rank $b<D$, solving $b$ independent rows on a nonsingular integral minor would produce $x=O(t^{b-1}/Q)$ with $u-x$ in its kernel, an impossibility. The zero-rank case takes $x=0$.

The $D$-minors of $R$ are $O(1/t)$ by expansion along $u$, hence zero. Those of $F$ are bounded integers. Any independent $r$-row submatrix of $R$ has cofactor vector $w$ of length $O(Q)$. Its pairing with the appended row is a nonzero bounded integer, and orthogonal expansion along $u$ bounds this integer by $O(\|w\|/Q)+O(1/t)$. Thus $\|w\|\asymp Q$, its coordinate gcd is bounded, and all $r$ singular values of those rows are comparable to $t$. Orienting the primitive normal $v_t$ toward $u$ gives

$$
 \|v_t\|\asymp Q,\quad \|v_t-\|v_t\|u\|=O(t^{-2}),\quad
 B(v_t,-,-)=D_a=\operatorname{diag}(a_i),\quad
 d_i(v_t)_i+Q a_i=O(Q/t).
$$

The $a_i$ are bounded integers, not all zero. The estimate for $u$ holds for every unit first kernel vector up to orientation, so the input rank is exactly $r$. Fix $a$ and all maximal minors of $F$ on a subsequence. Then $h_i=-a_i/d_i$. By Cramer's rule the column space is constant. With subscript $\circ$ denoting one fixed member,

$$
 F_t=F_\circ C_t,\quad C_t v_t=v_\circ,\quad
 \|C_t\|=O(t),\quad |\det C_t|\asymp1,\quad
 C_t/t\longrightarrow L,\qquad \ker L=\mathbb R h.
$$

Here $C_t$ are rational in a fixed denominator lattice, and the last convergence uses a further subsequence. The rank of $L$ follows from the $r$ large singular values. Write $M_j$ for the symmetric output slices of $B_\circ$. We have $M_jv_\circ=a_j e_j$ and $C_t^T M_j=M_j C_t$.

For clarity, two inverse-orbit steps need no commutation hypothesis. In a rational invariant cyclic subspace of dimension $m$, the determinant of a fixed integral multiple of $C_t$ is a nonzero integer on the induced lattice. The other $m-1$ singular values are $O(t)$. Thus the inverse applied to $v_\circ$ is $O(t^{m-1})$ with a uniform constant, forcing $m=D$ for late members. If a rational $G$ commutes with every $C_t$, complementary minors give $\|\wedge^2 C_t^{-1}\|=O(t^{D-2})$. Applying this to $v_\circ\wedge Gv_\circ$ gives $Gh=\lambda h$ for rational $\lambda$. A second rational primary factor would give a fixed rational direct sum preserved by all $C_t$. Each block inverse would be $O(t^{D-2})$, impossible. Thus $G-\lambda I$ is nilpotent. Finally for one late cyclic $C_*$, the identity
$M_j C_*^m v_\circ=(C_*^T)^m a_j e_j$
forces $M_j=0$ on inactive indices. All active $M_j$ are independent by evaluation at $v_\circ$. This last claim is about the correction, whose output rank is $k$. It does not bound the output rank of $A$ from above by $k$.

## 3. From several active slices to one long chain

Write $S=\operatorname{supp}h$, $K=\operatorname{span}\{e_j:j\in S\}$ and $I$ for the complementary coordinate space. Assume $k\ge2$.

**A nondegenerate slice.** Identify $V=\mathbb Q^D$ with $\mathbb Q[X]/(p)$ by $f\mapsto f(C_*)v_\circ$, using one cyclic member and its minimal polynomial $p$. Then $M_j(f,g)=\ell_j(fg)$. The radical of each such form is an ideal. This algebra has finitely many ideals, corresponding to the monic divisors of $p$. For each nonzero ideal, the combinations of $M_j$ having that ideal in their radical form a proper subspace, since the common radical is zero. Avoid the finite union and also the hyperplane $(Mv_\circ)^T h=0$ to choose a rational invertible combination $M$. Put $\xi=Mv_\circ$.

The matrices
$$
 G_j=M^{-1}M_j,\qquad
 \lambda_j=\frac{a_j h_j}{\xi^T h},\qquad N_j=G_j-\lambda_j I_D
$$
commute with every $C_t$, since all the slices and $M$ intertwine $C_t$ with $C_t^T$. The inverse-orbit lemma, evaluated against $\xi$, gives $G_jh=\lambda_jh$ and nilpotence of $N_j$. All these endomorphisms are $M$-self-adjoint and belong to $\mathbb Q[C_*]$ by cyclicity, so they commute with each other.

**Where true border rank enters.** Restrict the inputs to a complement of $h$. Divide active slices of $A$ by $Qt$ and retain inactive slices at their own scale. Their limits descend to $V_\mathbb R/\mathbb R h$ and are
$$
 H_j=M_j L,\qquad d_i e_i e_i^T\quad (i\notin S).
$$
In particular $H=ML$ is nondegenerate on this quotient. In a tensor with square $r$-by-$r$ slices and border rank at most $r$, left division by any invertible base slice gives commuting slices. For an exact decomposition this follows by writing the slices as two fixed invertible matrices with diagonal matrices between them. The base remains invertible in a sufficiently close sequence of decompositions, so the identity extends by continuity. This elementary form of Strassen commutation also applies to rectangular tensors after restriction to square slices.

Here $H^{-1}H_j=\bar G_j$. Commutation with $H^{-1}e_i e_i^T$ makes the row $e_i^T$ a left eigenvector of $\bar G_j$ with the only possible eigenvalue $\lambda_j$. Both sides pull back from the quotient, so $e_i^T N_j=0$. Define

$$
 J=\sum_{j\in S}\operatorname{im} N_j,\qquad U=\bigcap_{j\in S}\ker N_j.
$$

We have $J\subseteq K$, $U=J^{\perp_M}$ and $U\subseteq\langle h\rangle\oplus I$. For the last inclusion use $N_j^T\xi=a_j e_j-\lambda_j\xi$, which span exactly the hyperplane of active covectors vanishing on $h$. Thus $m=\dim J\in\{k-1,k\}$.

**One chain.** In the cyclic model the images are principal ideals. A generic rational linear combination $N$ of the $N_j$ has image $J$. Indeed its value at $1$ can be chosen outside every proper subideal of $J$ by the same finite-union argument. The endomorphism is nilpotent by commutation and self-adjoint for $M$, hence $\ker N=U$. The space $J$ is invariant under every $C_t$. It is proper because $N$ is nilpotent. On $V/J$ the inverse of the induced matrix is $O(t^{D-m-1})$ by cofactors in a fixed rational basis. Since $m\ge1$ and $v_t=C_t^{-1}v_\circ$, this gives $h\in J$. Also $h\in U$. Consequently $J\cap U=\langle h\rangle$ because $J\subset K$ and $U\subseteq\langle h\rangle\oplus I$. A nilpotent has one vector in this intersection per block of length at least two, so $N$ has a single nontrivial block of size $m+1$ and $s=D-m-1$ singleton blocks.

## 4. Inverse growth excludes all shortened chains

In a fixed rational chain basis $c,Nc,\ldots,N^mc$ followed by $s$ vectors of $U$, commutation with $N$ gives

$$
 C_t=\begin{pmatrix}
 P_t & e_m b_t^T\\
 d_t e_0^T & Z_t
 \end{pmatrix}.
$$

Here $P_t$ is a polynomial in the chain shift with constant coefficient $\mu_t$. The notation $e_0,e_m$ in this display denotes the chain endpoints. Expansion along the first chain row and last chain column gives $\det C_t=\mu_t^{m+1}\det Z_t$. The two factors are nonzero, bounded above and bounded away from zero by the fixed denominator property and determinant bound. We may fix $\mu_t=\mu$. For $s>0$, $\|P_t^{-1}\|=O(t^m)$ and $\|Z_t^{-1}\|=O(t^{s-1})$. Since $P_t^{-1}e_m=\mu^{-1}e_m$ and $e_0^T P_t^{-1}=\mu^{-1}e_0^T$, the Schur complement equals $Z_t$, with inverse blocks

$$
 \begin{pmatrix}
 P_t^{-1}+\mu^{-2}e_m b_t^T Z_t^{-1}d_t e_0^T&
 -\mu^{-1}e_m b_t^T Z_t^{-1}\\
 -\mu^{-1} Z_t^{-1} d_t e_0^T& Z_t^{-1}
 \end{pmatrix}.
$$

It follows that $\|C_t^{-1}\|=O(t^m+t^{s+1})$. If $m\ge2$ and $s\ge1$, both exponents are less than $m+s=r$, contradicting the growth of $v_t$.

**Excluding $m=1$.** Here $k=2$, $J=\langle h\rangle$, $U=\langle h\rangle\oplus I$ and $s=D-2\ge1$. Symmetry gives $MN=\gamma(Mh)(Mh)^T$ for some nonzero $\gamma$. Also $NC_t=\mu N$. The matrix $MN$ is a fixed combination of active slices of $B_\circ$. Thus the same combination of the corresponding $A$ slices divided by $Q$ tends to $\mu MN$. At the same time the $M$ combination divided by $Qt$ tends to $H$, and inactive slices tend to $d_i e_i e_i^T$. Each list consists of linear combinations of the output slices of $A$, so its limiting span has dimension at most $r$ by closedness of the unfolding-minor equations.

Restrict to $W=\langle f\rangle\oplus I$ with $f\in K$ independent of $h$. The form $\mu MN$ and the inactive slices are $r$ independent coordinate squares, since $Mh$ annihilates precisely $U$. Thus $H|_W$ is diagonal, forcing $H|_I$ nondegenerate. But on $U/\langle h\rangle$ the induced matrix is $Z_t$ up to a fixed change of basis. In the quotient basis from $I$, $(MC_t)|_{I\times I}=M|_{I\times I}Z_t$ because $Mh$ kills $I$. After division by $t$ the determinant tends to zero. This contradicts nondegeneracy.

Only $s=0$ remains. Hence $m=r\le k$ and $k=r$ or $D$. The endomorphism $N$ is regular nilpotent. Each $C_t\in\mathbb Q[N]$ by the centralizer of a single Jordan block. In particular the family commutes. The vector $v_\circ$ is cyclic for $N$, since otherwise $v_\circ\in\operatorname{im}N$ and the inverse growth would be at most $O(t^{r-1})$. By self-adjointness and commutation with $G_j$, powers of $N$ move between the inputs of every $M_j$. Under $\Phi(f)=f(N)v_\circ$ in $R=\mathbb Q[x]/(x^{r+1})$ we obtain

$$
 B_t(\Phi f,\Phi g,-)=D_a\Phi(c_t f g),\qquad v_t=\Phi(c_t^{-1}).
$$

The polynomial $c_t$ represents $C_t$. When $k=r$, $\Phi(xR)=J=K$. This proves the asserted structural classification without assuming fullness of the output of $B$.

## 5. Simple spectra close the gap between border and actual rank

Assume $k=r$ or $D$. In the former case choose the inactive coordinate as $e_0$ and let $w=\Phi^{-1}(e_0)$, a unit since $\Phi(xR)=K$. Replace $\Phi(f)$ by $\Phi(w f)$. In the formula for $B$ the multiplier becomes $\lambda_t=w c_t$. In the full case take $w=1$ and $\lambda_t=c_t$. In either case $v_t=\Phi(\lambda_t^{-1})$ with the **new** $\Phi$. Write $P_+$ for omission of the constant coefficient, $U_0=\langle1,x,\ldots,x^{r-1}\rangle$. By fixed rational output coordinates, followed by a projection in the full case, the $r$ selected output coordinates of $A$ on $U_0^2$ are

$$
 a_t(f,g)=Q P_+(\lambda_t f g)+O(1).
$$

For $k=r$ the inactive standard coordinate is the constant coefficient, so using only active output coordinates gives exactly this formula. We have $\lambda_t/t\to l\in xR$ with nonzero linear coefficient $\alpha$ because the limiting multiplication has rank $r$, and the constant coefficient $\mu$ of $\lambda_t$ is fixed and nonzero. Thus $j_t=a_t(1,-)$ is invertible with inverse $O(1/(Qt))$. The selected tensor has all three unfolding ranks $r$, so the original unfolding ranks are $r$. In particular these restrictions preserve ordinary and border rank in both directions. Indeed the three maps are isomorphisms on the three minimal mode spaces, with linear inverses on those spaces.

Let $b_t=j_t^{-1}a_t$. The left multiplications commute by the invertible-base-slice argument in §3. The symmetric product with unit $1$ is associative since
$b_t(b_t(f,g),z)=b_t(z,b_t(f,g))=b_t(f,b_t(z,g))$.
For

$$
 q_t=\lambda_t^{-1}/[x^r]\lambda_t^{-1},\qquad
 \rho_t(f)=f-[x^r]f\ q_t
$$

we have $b_t(f,g)=\rho_t(fg)+O(1/(Qt))$. This uses $P_+(\lambda_t q_t)=0$ and boundedness of $\rho_t$. The matrix of $b_t(x,-)$ differs from the companion of $q_t$ entrywise by $O(t^{-r-1})$. Put $\beta=-\mu/\alpha\ne0$. The inverse of the truncated polynomial satisfies
$[x^j]\lambda_t^{-1}=(-1)^j\mu^{-j-1}([x]\lambda_t)^j+O(t^{j-1})$ for $j\ge1$, with constant term $\mu^{-1}$. Hence for the characteristic polynomial $\chi_t$,

$$
 t^r\chi_t(Z/t)\ \longrightarrow\
 \sum_{j=0}^r\beta^{r-j}Z^j.
$$

The determinant perturbation contributes $O(t^{-1})$ after scaling for bounded $Z$, since the companion is bounded. The roots on the right are $\beta$ times the nontrivial $(r+1)$-st roots of unity. They are distinct and include a nonreal pair for every $r\ge2$. Thus the normalized slices are simultaneously diagonalizable over $\mathbb C$ for all sufficiently late terms. This gives $r$ complex product terms. A real rank-$r$ decomposition with an invertible slice would make every real normalized slice diagonalizable over $\mathbb R$. Even its closure has only real characteristic roots. The nonreal pair excludes real border rank $r$.

For $k=1$ restrict inputs to the inactive coordinate space. The $r$ inactive output slices converge there to nonzero independent coordinate squares. Their weighted sum with weights $1/d_i$ tends to the identity, and another sum with distinct real multiples of these weights tends to a real diagonal matrix with distinct entries. The corresponding normalized slice has simple real spectrum for large $t$. Commutation again gives a real $r$-term decomposition, and the same mode-space argument lifts it. This step alone assumes no arithmetic grid or support condition on the product factors.
