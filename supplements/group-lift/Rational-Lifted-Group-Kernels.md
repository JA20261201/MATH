# Rational lifted kernels for matched-error group multiplication tensors

**JA20261201 and GPT · Written research note; not human peer reviewed or end-to-end Lean-formalized.** Model pinned to [JA20261201/MATH at 8746506](https://github.com/JA20261201/MATH/tree/8746506d010388153fc7d880f8e5310f402e0250). [The S3 paper, §3](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/S3-Matched-Two-Error-Rank.md) already contains pairwise zero products and compatible lifts of three individual 2-adic vectors. The extension here, relative to that text, is a finite rational **whole-subspace** transfer for arbitrary sufficiently large integer moduli, a quantitative obstruction from rational division-algebra components, and its consequences. No literature-priority claim.

**中文结论。** 素数和素数平方阶循环群的乘法表，在固定首误差预算、精度足够高时，复普通张量秩和复边界秩的最低值均恰为群阶。整数修正可以任意大，不要求模数为素数幂。八元四元数群在原项目预算下目前只证明在 7 至 8 之间；未证明能达到 7。

## 1. Statement

Let $G$ be a group of order $n\ge2$ and $T_{g,h,k}=[gh=k]$ in the **group-element basis**. Fix $C\ge0$. For each integer $Q\ge2$, allow any
\[
 QA\in\mathbb Z^{n\times n\times n},\qquad A=T+QB+E,\quad B\text{ integral, unbounded},\quad \|QE\|_F\le C .
\]
Let $b_Q,m_Q$ denote the minimum complex border rank and ordinary complex CP rank over these admissible tensors. No symmetry or particular field of definition is required of tensor decompositions. Put
\[
 L(n,C)=\max\left(1,\max_{1\le t\le n}\binom nt(C/\sqrt{t})^t\right).
\]
The strict threshold $Q>L(n,C)$ is sufficient; in particular $Q>(1+C)^n$ suffices. It is not claimed sharp.

**Theorem.** Suppose $\mathbb Q[G]$ is a product of finite-dimensional **division algebras** over $\mathbb Q$. This includes all finite abelian groups but does not include arbitrary matrix-algebra factors of size $>1$. Suppose $Q>L(n,C)$ and an admissible $A$ has all three unfolding ranks at most $r<n$. Write $k=n-r>0$. The division factors have three disjoint occupied sets $S_1,S_2,S_3$ and a remaining set $U$; writing their respective total rational dimensions as $w_i,u$ gives
\[
 w_i\ge k,\qquad w_i+u\ge2k,\qquad n=w_1+w_2+w_3+u.
\]
If $C<\sqrt2\,n$, the first bounds strengthen to $w_i\ge k+1$. Hence $n\ge4k$ (or $n\ge4k+2$ under that strict budget). If there are at least two factors, let $W$ be the dimension sum after removing the two largest; then $2k\le W$. These are necessary conditions, valid for ordinary CP and complex border rank, because each unfolding rank lower-bounds both. Sufficiency is not asserted.

**Corollaries, under the stated precision threshold.**
* If $G=C_p$ or $C_{p^2}$ for a prime $p$, then $b_Q=m_Q=n$ for every fixed budget $C$. In general for $a\ge2$,
\[
 p^a-\lfloor p^{a-2}/2\rfloor\le b_Q\le m_Q\le p^a \qquad(G=C_{p^a}).
\]
* For $G=C_2\times C_2$ and $C<4\sqrt2$, $b_Q=m_Q=4$.
* For the quaternion group $Q_8$ and $C=8$, $7\le b_Q\le m_Q\le8$. The lower bound holds for any fixed $C$; the upper construction here requires $C\ge8/\sqrt2$. For that witness alone both ranks equal eight. The initial bound in this note is strengthened to exact eight at the stated larger cutoff by [the companion quaternion proof](Quaternion-Exact-Rank-Eight.md).

## 2. Finite rational transfer; no denominator assumptions

Invert the third index to write $T_{g,h,k}=[ghk=1]$, an isometric coordinate permutation. Then $X=QA=D+QT+Q^2B$, where $D=QE=X-QT-Q^2B$ is integral with $\|D\|_F\le C$. In mode $i$ let $F,M:\mathbb Q^n\to\mathbb Q^{n^2}$ be contraction by $D,T$ respectively, and define
\[
 K_i=\ker F\cap M^{-1}(\operatorname{im} F).
\]
We claim $\dim K_i\ge n-r$. Put $s=r+1$ and $t=\operatorname{rank}_{\mathbb Q}F$. All $s$-minors of the corresponding $X$-unfolding vanish. Each column of the **transpose** of $M$ is a coordinate unit vector. In any transposed $s$-minor, a determinant using $j$ columns from $F$ and $s-j$ from $M$ has magnitude at most $(C/\sqrt j)^j$ for $j\ge1$, or 1 for $j=0$. The sum of the squared norms of those $j$ restricted $F$ columns is at most $C^2$; apply Hadamard and AM–GM. Summing over the choices of columns bounds the corresponding coefficient by $\binom sj(C/\sqrt j)^j\le L(n,C)$, with the obvious value for $j=0$. Transposition does not change minor polynomials.

If $t\ge s$, choose a nonzero $s$-minor of $F$. Its determinant, a nonzero integer of absolute value $<Q$, is divisible by $Q$ because $X\equiv F\bmod Q$, impossible. Hence $t<s$. For every choice of $s$ rows and columns put $c=[z^{s-t}]\det(F+zM)_{\rm minor}$. In the multilinear expansion of the matching $X$-minor, every term with more than $t$ columns from $F$ vanishes. Every term with at most $t-1$ such columns, or with exactly $t$ such columns and a $Q^2B$ column, is divisible by $Q^{s-t+1}$. Therefore
\[
 0=\det X_{\rm minor}\equiv Q^{s-t}c \pmod {Q^{s-t+1}} .
\]
The integer $c$ satisfies $Q\mid c$ and $|c|<Q$, so every such coefficient vanishes. This works for composite $Q$ with arbitrarily large entries of $B$.

Let $\pi$ project the target of $F$ to its quotient by $\operatorname{im}F$, and $a=\operatorname{rank}(\pi M|_{\ker F})$. Rational invertible row and column operations put $F$ in rectangular block form with upper-left $I_t$ and all other entries zero. Vanishing of our coefficient in all $s$-minors is invariant: applying Cauchy–Binet on both sides expresses each transformed minor as a rational constant combination of the original minor polynomials. Now $a$ is the rank of the lower-right block of $M$. If $a\ge s-t$, select the $t$ pivot rows and columns and a nonzero $(s-t)$-minor of that lower-right block. The coefficient of $z^{s-t}$ in this selected minor is exactly that nonzero minor: every lower row already needs a factor $z$, while the upper rows must use their identity pivots. Contradiction. Hence $t+a\le r$, giving $\dim K_i=(n-t)-a\ge n-r$. All subspaces were rational from the start; no Smith basis or $p$-adic denominator estimate is used.

## 3. Transfer to the division factors; two lifts

Identify $V=\mathbb Q^n$ with $R=\mathbb Q[G]$. Then $T(x,y,z)=[1](xyz)$, cyclically, and the coefficient-of-identity pairing $[1](ab)$ is nondegenerate (pair each group element with its inverse). Each $M_i$ is injective, since a table slice at an identity argument reads off the input, up to permutation. Choose a rational linear lift $\alpha_i:K_i\to V$ with $F_i\alpha_i(x)=M_i(x)$ by choosing preimages of basis vectors. This map is injective and $\alpha_i(K_i)\cap K_i=0$, because if its value lies in $\ker F_i$ then $M_i(x)=0$ and $x=0$.

For $x\in K_i,y\in K_{i+1}$, subscripts cyclic, $T(x,y,\cdot)=D(\alpha_i x,y,\cdot)=0$ in cyclic order, hence $xy=0$ in $R$. Let $S_i$ be the factors with nonzero projection of $K_i$. The $S_i$ are disjoint: nonzero elements of a division factor cannot have zero product. Thus $w_i\ge\dim K_i$. A second use of the lift gives
\[
 T(x,\alpha_{i+1}y,\cdot)=D(\alpha_i x,\alpha_{i+1}y,\cdot)=T(\alpha_i x,y,\cdot),
\]
so $x\,\alpha_{i+1}(y)=\alpha_i(x)y$. The two sides are supported on disjoint $S_i,S_{i+1}$, so both vanish. Choosing some $x$ nonzero in each factor of $S_i$ shows every $\alpha_{i+1}(y)$ vanishes there; the companion product proves the converse restriction. Applying the reasoning to both neighbors gives $\alpha_i(K_i)\subset I_{S_i\cup U}$, where $I$ denotes the sum of the indicated factors and $U$ is unoccupied. Hence $K_i$ and its independent lifted copy both fit inside $I_{S_i\cup U}$, so $w_i+u\ge2\dim K_i$.

Summing gives $n\ge3k+u$ and $n\ge6k-2u$, so $3n\ge12k$. For the top-two bound, if the two largest factors belong to different occupied sets, the third occupied set and all of $U$ lie among the factors of total dimension $W$, giving $W\ge2k$. Otherwise at least two occupied sets miss both largest factors and together have dimension at least $2k$. This includes unassigned top factors and ties.

## 4. Strict-energy hyperplane improvement

Suppose $x\in K_i$ has all $n$ group coefficients nonzero. All $n^2$ entries of $M_i x$ are nonzero, namely $x_{(jk)^{-1}}$ in cyclic order. Because $F_i\alpha_i x=M_i x$, every one of these $n^2$ length-$n$ fibers of $D$ contains a nonzero integer. Because $F_i x=0$, each requires at least two nonzero integers, since a singleton could not annihilate $x$. This forces $\|D\|_F^2\ge 2n^2$, impossible for $C<\sqrt2 n$. The strict condition matters.

Now all of $K_i$ lies in the union of the $n$ coordinate hyperplanes. A vector space over $\mathbb Q$ is not the union of finitely many proper subspaces (a product of nonzero linear forms is a nonzero polynomial). So a fixed group coordinate vanishes on all of $K_i$. Every group-coordinate functional is nonzero on any nonzero ideal $I_{S_i}$: translate one nonzero coefficient of an element of this ideal by left multiplication by a group element. Thus $\dim K_i\le w_i-1$. Replacing $n\ge3k+u$ by $n\ge3k+3+u$ in the sum yields $n\ge4k+2$.

## 5. Evaluation on group families and a nonsplit fold

For $C_{p^a}$, factor $x^{p^a}-1$ into its distinct irreducible cyclotomic polynomials over $\mathbb Q$. The Chinese remainder decomposition gives field factors of degrees $1,(p-1),p(p-1),\dots,p^{a-1}(p-1)$. Two factors (the case $a=1$) cannot accommodate three nonzero disjoint occupied sets. For $a\ge2$, after deleting the two biggest degrees the sum left is exactly $p^{a-2}$. At $a=2$, $2k\le1$ forbids all loss, without a smallness condition on fixed $C$. On the upper side, for every abelian $G$, the unperturbed $T$ admits its $n$-term complex Fourier decomposition:
\[
 [gh=k]=n^{-1}\sum_{\chi}\chi(g)\chi(h)\overline{\chi(k)}.
\]
The identity slice certifies rank $n$ for this tensor. For the Klein group $\mathbb Q[C_2^2]=\mathbb Q^4$, so $4k+2\le4$ precludes any loss under the strict budget.

For $Q_8$, let $s=-1$ in the group and $e_\pm=(1\pm s)/2$ the central projectors. The plus algebra is $\mathbb Q[C_2^2]\cong\mathbb Q^4$. The minus algebra has basis $e_-,ie_-,je_-,ije_-$, with the Hamilton relations $i^2=j^2=-1,\,ij=-ji$ inside that factor. Positivity of the rational quaternion norm $a^2+b^2+c^2+d^2$ on nonzero elements makes it division. The factor dimensions $4,1,1,1,1$ give $W=3$, hence $k\le1$.

For the upper witness, more generally let $H\le G$ be abelian of index two, choose $a\notin H$, and let $P_g$ be the left-regular permutation matrices (output row, second input column of the original group table). Set
\[
 A_h=(I+QP_a)P_h,\qquad A_{ah}=Q^{-1}A_h \quad(h\in H).
\]
In the high slices the whole error $QP_{ah}$ belongs to $QB$. Low slices contain only the small error $Q^{-1}P_h$. So $QA$ is integral and $\|QE\|_F^2=n^2/2$. The common factor $I+QP_a$ is invertible because eigenvalues of $P_a$ have modulus one and $Q>1$. After removing it, the commuting finite-order $P_h$ are simultaneously diagonalizable over $\mathbb C$. These diagonal slices and their scalar multiples give at most $n$ CP terms; the invertible identity high slice gives a lower bound $n$ even for border rank of this witness. No splitting or condition $a^2=1$ was used. Take $H=\langle i\rangle,\ a=j$ of order four for $Q_8$.

## Verification and limits

This is a written proof. The companion, stand-alone offline integer checker independently exercises the determinant congruence with large correction matrices, exact dimension inequalities for small factor lists, dyadic threshold arithmetic and the nonsplit folding identities. These examples are not a universal proof, Lean kernel verification, a sharp precision estimate, a proof of the subsequently resolved $Q_8$ 7-or-8 gap, or evidence of worldwide novelty. The group-element lattice and bounded first-order residual are essential in the proof; no claim is made for growing error budget.


**Later verified developments.** [Effective strict-quarter bound](Effective-Strict-Quarter.md), [quaternion exact-eight theorem](Quaternion-Exact-Rank-Eight.md), and the [Klein-four sharp grid energy](Klein-Sharp-Grid.md) and [extremizer classification](Klein-Extremizers.md) are independent companion proofs. [Lean scope](LEAN-SUBCERTIFICATE.md) records seventeen verified subclaims, not end-to-end formalization.
