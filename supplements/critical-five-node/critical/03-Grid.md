# Arithmetic rigidity at the critical grid

This note supplements [the support theorem](01-Support.md). In addition to its hypotheses require $PA$ integral with $P=o(t^3)$. This includes the critical mesh $P\asymp t^2$. The lattice arguments work for a general positive scale $P$. Statements invoking the dyadic star theorem use $Q=2^q$, $P=2^p$, $0\le p\le q$ and the original integral diagonal coordinates. An upper bound $p\le 2q/r+O(1)$ can be raised to this scale without harming integrality.

## 1. Lattice lemma

On a fixed critical flag, choose $r$ independent integer rows $R$ of the off-diagonal unfolding. They have norm $O(t)$, smallest positive singular value $\gg t$ and primitive kernel normal $v=v_t$ of norm $\asymp Q$. The gcd $g$ of the $r$-minors is $O(1)$ by the cofactor bound. The same statements hold for any new integral $r$-by-$D$ matrix with this kernel, norm $O(t)$ and full rank. Indeed its cofactor vector is a nonzero integer multiple of $v$ of length $O(t^r)$, forcing that multiple bounded and each singular value comparable to $t$.

The embedded adjugates of the $r$-column minors, combined by Bézout, give an integer matrix $J$ with $RJ=g I_r$. Every integral row $y$ with $yv=0$ satisfies $y=(yJ/g)R$, so a nonzero such row has length $\gg t$. In particular all coordinates of $v$ are nonzero for large $t$ even when $h_i=0$. The same holds for the actual kernel vector $u$ by $\|v-\|v\|u\|=O(t^{-2})$ and integrality of $v$.

For any symmetric integral matrix $H$ with $Hv=0$ there is a unique symmetric $W$ with $H=R^T W R$. Taking the right inverse $J/g$ gives denominator dividing $g^2$, while a real right inverse of norm $O(1/t)$ gives $\|W\|\ll\|H\|/t^2$. The two statements use the same $W$ by uniqueness. All these conclusions allow a fixed rational change of coordinates and fixed clearing factors. In particular the transformed primitive normal changes by at most a fixed bounded rational factor, as is seen by clearing the change and its inverse.

**Exact annihilation on inactive outputs.** If $i$ is inactive then its correction slice vanishes and
$$
 H_i=PA_i=P d_i e_i e_i^T+O(P/t).
$$
Every row except row $i$ has length $O(P/t)$ and kills $u$, so its value on $v$ is an integer $O(P/t^3)=o(1)$, hence zero. Thus $H_i v$ is supported on coordinate $i$. But $u^T H_i v=0$ by symmetry and $u_i\ne0$, so $H_i v=0$ exactly. Consequently
$$
 PA_i=R^T W_i R,
$$
with the $W_i$ in a fixed denominator lattice and $O(P/t^2)$. In particular a subquadratic mesh is impossible here. The next two arguments exploit entrywise discreteness away from a single diagonal position even when $P/t^2$ grows.

## 2. One active coordinate forces a genuine star

Let the active coordinate be $0$. The only nonzero correction slice is
$$
 M_t=\begin{pmatrix}m_t&b_t^T\\b_t&L_t\end{pmatrix},
 \qquad R=[b_t,L_t].
$$
These are exactly the nonzero off-diagonal rows of the first unfolding, so $R$ has row rank $r$. The equation $Rv=0$ gives $b_t=O(1)$ because $v_I/v_0=O(1/t)$ and $L_t=O(t)$, with $I$ denoting the inactive coordinates. The central row of $M_t v=a_0 e_0$ then gives $m_t=O(1/t)$, hence $m_t=0$. Fix $b_t=b$ and take $L_t/t\to L$ invertible.

The inactive slices converge to $r$ independent coordinate squares. Since output rank is at most $r$, $A_0$ is in their span. The coefficients in the expansion of $A_0/(Qt)$ in this basis are bounded because the limiting coordinate squares are independent. In particular the off-diagonal entries of $A_0/(Qt)$ are $O(1/t)$, so $L_t$ is a diagonal matrix plus $O(1)$ and every diagonal entry is comparable in magnitude to $t$. Let $r_i$ be row $i$ of $R$ and $n_i=(L_t)_{ii}$. We have $r_i/n_i=e_i^T+O(1/t)$ in the original $D$ coordinates. Consequently
$
 PA_i-\frac{P d_i}{n_i^2}r_i^T r_i=O(P/t).
$
Applying an $O(1/t)$ right inverse on both sides shows $W_i$ differs from $(P d_i/n_i^2)e_i e_i^T$ in leaf coordinates by $O(P/t^3)=o(1)$. Thus every entry outside position $ii$ is exactly zero by discreteness, and the $ii$ entry is nonzero since the slice is nonzero. Writing $A_0=R^T\Delta_t R$ with diagonal $\Delta_t$, the leaf block gives
$$
 L_t\Delta_t L_t=Q L_t+O(1/t),
 \qquad \Delta_t L_t=Q I_r+O(t^{-2}).
$$
Here $L_t^{-1}=O(1/t)$. Each diagonal entry of $\Delta_t$ has magnitude comparable to $Q/t$. Hence off-diagonal entries of $L_t$ are $O(1/(Qt))$ and vanish by integrality. There are no zero $b_i$ since all $v_i$ are nonzero.

Therefore the actual tensor is a sum of precisely $r$ products with the two repeated input factors proportional to $b_i e_0+(L_t)_{ii}e_i$. Dividing each by its gcd and choosing sign gives the balanced primitive star form. The arguments of this section use only the input flag and the output unfolding bound. No a priori assumption on factor sparsity or factor heights was imposed.

**Dyadic consequence at $P\asymp t^2$.** If $r\ge3$ and $|d_i|\in 2^\mathbb Z$ on all leaves, the [frozen factorial theorem](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/unscaled-rank-saving/Adaptive-Star-Factorial-Criterion.md) now forces
$$
 d_0/(r-1)!\ \in\mathbb Z[1/2].
$$
That theorem also constructs stars when this condition holds. Its consecutive-node construction has only central correction output, so the converse is in this branch. For general nonzero rational weights its §2, which does not require dyadic-unit leaves, places the primitive leaf slopes on a single affine rational parameter after extraction. This invoked step uses the $S$-adic Subspace Theorem as stated there. The finitely many signs, bounded gcds and $b_i$ can be fixed. Thus the original $M_t$ form an affine pencil $M_*+(y_t-y_*)D$ on a further subsequence and the relative matrices $M_*^{-1}M_t$ commute. For $r=2$ the one-class conclusion also follows directly from the two-term reciprocal cancellation, or from the same §2 argument where two classes would require $r\ge4$. This proves existence of a commuting subsequence, without asserting that a mixture of distinct pencils commutes before extraction.

## 3. Exactly one inactive coordinate is impossible

Let $k=r$, using the changed chart $\Phi$ with $\Phi(1)=e_0$ of [§5](01-Support.md). Let $\lambda_t=\mu+a_t x+\cdots$, where $\mu\ne0$ is fixed and $|a_t|\asymp t$. We use the $r$-row map
$$
 R(f)=P_+(\lambda_t f),
$$
in the coefficient basis of $xR$. Its entries are in a fixed denominator lattice. It kills precisely $\lambda_t^{-1}$, the transformed normal. Thus the lattice lemma, after fixed denominator clearing, applies to the inactive slice $A_0$ in this chart. The limit of $R/t$ is multiplication by $l=\lim\lambda_t/t$, with first row $\alpha[x^0]$, $\alpha\ne0$. The limit of the inactive slice is $d_0[x^0]^{\otimes2}$. The first row $r_1$ satisfies $r_1/a_t=[x^0]+O(1/t)$. Subtract $(P d_0/a_t^2)r_1^T r_1$ from the inactive slice multiplied by $P$, and use an $O(1/t)$ right inverse of $R$ on both sides. In the middle matrix every entry except the first diagonal one is $O(P/t^3)=o(1)$, hence zero by discreteness. Consequently $A_0$ is a nonzero scalar multiple of $\sigma_t^{\otimes2}$, with
$$
 \sigma_t(f)=[x^0]f+\frac{\mu}{a_t}[x^1]f.
$$

The active output slices are independent on $U_0^2$ by the base slice $a_t(1,-)$ from §5. The output rank bound puts $A_0$ in their span. Left division by the base slice gives $b_t$ as in §5, so $\sigma_t(f)\sigma_t(g)=\sigma_t(b_t(f,g))$ for $f,g\in U_0$. To see this, the left side is a linear functional of $b_t(f,g)$, and setting $f=1$ identifies that functional as $\sigma_t$.

But $\sigma_t$ kills $\lambda_t^{-1}$ and $x^2$, so $\sigma_t(\rho_t(x^2))=0$ even if $r=2$. The estimate $b_t(x,x)=\rho_t(x^2)+O(1/(Qt))$ yields
$$
 |\mu/a_t|^2=O(1/(Qt)).
$$
This is impossible because the left side is comparable to $t^{-2}$ and $r\ge2$. This exclusion holds without any assumption about the signs, square classes or support of a decomposition.

**Together.** For all dyadic-unit diagonal targets and $r\ge4$, any remaining critical-grid competitor of complex border rank at most $r$ has full limiting support, has actual complex rank $r$, and cannot have real border rank at most $r$. In particular there is **no such real-border or real-rank competitor** in the single-block model with those weights. This last unconditional result follows without resolving the full-support complex grid question.

## 4. A quantitative gap above the critical exponent

The preceding arguments give more than a constant-gap obstruction. For $Q=2^q$, $P=2^p$ with $p\le q$, suppose the one-active-coordinate branch occurs with
$$
 P=o(t^{2+1/r}).
$$
The star conclusion of §2 applies. Replace the raw diagonal entries $n_i=(L_t)_{ii}$ by the positive primitive values $a_i'=|n_i|/g_i$ with $g_i=\gcd(n_i,b_i)$, retaining signs in the central data. All $g_i$ and signs can be fixed by extraction. The private slices have
$$
 PA_i=h_i(a_i' e_i+c_i e_0)^{\otimes2},\qquad
 h_i\in\mathbb Z\setminus\{0\},\quad (a_i')^2 h_i=P d_i+O(P/t).
$$
Integrality of $h_i$ follows from coprimality of the primitive entries. We have $|h_i|\asymp S=P/t^2$, so $S$ is bounded below. In the central slice $A_0=R^T\Delta_t R$, the $ii$ entry directly gives $(\Delta_t)_{ii}=Q/n_i+O(t^{-3})$. Thus
$$
 \sum_i\frac{C_i}{a_i'}=\frac{d_0+O(1/t)}{Q},\qquad
 C_i=\operatorname{sgn}(n_i)b_i^2/g_i\in\mathbb Z\setminus\{0\}.
$$
The numerator $J=(\prod_i a_i')\sum_i C_i/a_i'$ is a bounded nonzero integer, fixed on a subsequence. Multiplication yields
$$
 J^2\prod_i |h_i|=\frac{P^r}{Q^2}\,d_0^2\prod_i |d_i|
                  +O(S^r/t).
$$
The error is $o(1)$. Both sides before the error term are in a fixed rational denominator lattice because $P^r/Q^2$ is a power of two bounded below. Thus equality holds exactly. In particular the odd parts of every $|h_i|$ lie in a fixed finite set, even for general fixed rational weights.

Choose $p_0=\lceil 2q/r\rceil+C$ for a fixed sufficiently large integer $C$. Since $|h_i|\asymp S$ and the odd parts are bounded, all $\tilde h_i=h_i 2^{p_0-p}$ are bounded nonzero **integers**. Pass to a subsequence fixing them and $2^{r p_0-2q}$. We have obtained exactly the arithmetic inputs of §§2–3 of the [factorial theorem](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/unscaled-rank-saving/Adaptive-Star-Factorial-Criterion.md) with $P_0=2^{p_0}$:
$$
 a_i'=\sqrt{P_0 |d_i/\tilde h_i|}+O(1),\quad
 \sum_i C_i/a_i'=J/\prod_i a_i',\quad
 J^2\prod_i|\tilde h_i|=2^{r p_0-2q}d_0^2\prod_i|d_i|.
$$
This arithmetic renormalization does **not** claim $P_0 A$ is integral. The cited proof after its arithmetic reduction uses exactly these relations. It yields the affine-pencil subsequence for general rational weights, and for $r\ge3$ and dyadic-unit leaves forces $d_0/(r-1)!\in\mathbb Z[1/2]$.

For $r\ge4$ and all diagonal weights dyadic units, no real-border-rank-$r$ family can therefore have $P=o(t^{2+1/r})$. Indeed any such family has a fixed flag subsequence, the nonsingleton branches have a nonreal spectrum, and the singleton branch violates the factorial condition. Equivalently, uniformly at fixed height and error constants, the real-border and ordinary real-rank budgets require
$$
 \boxed{\ p\ \ge\ (2/r+1/r^2)q-O(1).\ }
$$
Otherwise one could choose a violating sequence with ratio $P/t^{2+1/r}$ tending to zero. The identical bound applies to complex border competitors along a proper-support fixed flag, by §3. The general full-support complex case is separate. The bound inherits the ineffective step of the cited $S$-adic theorem.
