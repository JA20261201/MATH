# A five-node critical grid with an exact real/complex rank transition

Research note. Not peer reviewed. The explicit five-node construction is recovered from the interrupted critical-height investigation. Its finite precision rank profile, determinant/hyperplane lower bound for *real border rank*, and independent quotient checks below are the additional audit. All assertions here are about this tensor family, not all diagonal approximations. Real border means Euclidean closure of real decompositions.

**Theorem.** Let $q\ge2$, $Q=2^q$, $n=2^{\lceil q/4\rceil}$, $P=n^2$ and $I=\{0,3,4,9,36\}$. For any fixed nonzero integral weights $d_i$ divisible by $5132160^2$, the construction below gives a real tensor $A$ with input symmetry and an integral correction $B$ such that
\[
 PA\in\mathbb Z^{5\times5\times5},\quad QA\in\mathbb Z^{5\times5\times5},\quad
 \|B\|_\infty=O(Q^{1/4}),\quad \|A-\sum_{i\in I}d_i e_i^{\otimes3}-QB\|_\infty=O(Q^{-1/4}).
\]
All five coordinates of the limiting input normal are nonzero. The complex ordinary and border ranks are $4$. The real ordinary and border ranks are **$5$ for $2\le q\le12$, $6$ for $q\ge13$**. This separates the two fields at the same grid for the very same approximant. The large fixed weights are a sufficient clearing condition; this does not construct the all-ones target at critical precision.

### Construction and reduction to a four-dimensional algebra

Model a vector of five inputs by the unique degree-$\le4$ interpolant evaluated on $I$. Define $P_0(z)=\prod_{i\in I}(z-i)$,
\[
\begin{aligned}
 m(z)&=z^4+(n-39)z^3+(n^2-26n+277)z^2+(n^3-13n^2+72n-936)z+n^4+36n^2+1296,\\
 L(z)&=(n-13)z-n^2+36,\\
 S(z)&=133 z^4-3458 z^3+14364 z^2-46656,\quad K=n^6+S.
\end{aligned}
\]
Let $H(F)$ and $J(F)$ be respectively the quotient and remainder on division of $F$ by the monic $m$. For inputs $f,g$, $F=fg$, define
\[
 P A_i(f,g)=-d_i\{L(i)F(i)+K(i)H(F)(i)\},\qquad B_i(f,g)=-d_i (n^4/Q)H(F)(i).
\]
Expansion gives $Lm+K=(n-13)P_0$. Thus the displayed $PA_i$ equals **$-d_i L(i)J(F)(i)$**. The resulting tensor is algebra multiplication in $\mathbb R[z]/m$ with a surjective map on each input and an injective map on output. For injectivity, $L$ cannot vanish identically; at least four nodes have $d_i L(i)\ne0$, and a remainder has degree at most three. Splittings of the three maps give inequalities in the reverse direction, so ordinary and border rank are unchanged by these maps over $\mathbb R$ or $\mathbb C$.

The five basis Lagrange polynomials have denominators dividing $D=\operatorname{lcm}_{i\in I}|P_0'(i)|=5132160$. Monic division preserves their squared denominator bound, giving integrality for $B$ and $PA$; $n^4/Q\in\{1,2,4,8\}$ and $P\mid Q$ for $q\ge2$. For degrees $\le8$, the quotient $H(F)$ is $[z^{-4}C(1/z)F(z)]_+$, where $C(x)$ modulo $x^5$ is the inverse of $x^4m(1/x)$. Its four nonconstant coefficients are $39-n,1244-52n,38649-2053n,1197931-75712n$; each is affine in $n$. The height bound follows. The error times $P$ has output $-d_i\{((n-13)i+36)F(i)+S(i)H(F)(i)\}=O(n)$. Also $H(mg)=g$, so the evaluation vector of $m$ is a common diagonal contraction for $B$ and a kernel for $A$. Each $m(i)/n^4\to1$. The gcd of the five integral $m(i)$ divides $D$ (Lagrange leading-coefficient identity $\sum_i m(i)/P_0'(i)=1$), so a primitive normal still has full limiting support on any fixed subsequence. In the original basis the off-diagonal rows have exactly this common kernel: for a polynomial $w$ with $H(wg)(i)=c_i g(i)$ for every $g$, using $g=1$ gives $c_i=[z^4]w$ independent of $i$. Subtract $c_i m$; then for the remainder $v$ one must have $H(vg)=0$ for all $g$. If $v\ne0$, choosing $g=z^4$ contradicts this.

### Which real algebra occurs?

The descending coefficients of $\Delta(n)=\operatorname{disc}_z m$ are
```
125, 3900, 64660, 480428, -8324910, -81836092, -557801556,
-3053760684, -13454052639, -70622502912, -311374453536,
-787054993920, -995634374400
```
These integers can be checked by the degree-$12$ resultant calculation in `check_hankel.py`. The degree bound follows by scaling $z=nw$: the monic scaled polynomial $m(nw)/n^4$ has bounded coefficients for large $n$, and its discriminant equals $n^{-12}\Delta(n)$. The displayed polynomial has just one sign change. Since $\Delta(8)=-500067278434048$ and $\Delta(16)=136355403124758784$, it has precisely one positive zero between those parameters (Descartes and continuity). At positive dyadic $n\le8$ a negative quartic discriminant gives two simple real roots and one nonreal conjugate pair. For $n\ge16$ the number of simple real roots is constant, and is zero: the scaled polynomial tends to $w^4+w^3+w^2+w+1$, whose four roots are distinct and nonreal. Thus the real algebra changes from $\mathbb R^2\times\mathbb C$ to $\mathbb C^2$. Over $\mathbb C$ it is $\mathbb C^4$ in both regimes; a unit slice and the four evaluations prove both complex ranks equal four.

### Exact real *border* rank without a border-additivity assumption

For a real bilinear map $V\times\mathbb R^d\to\mathbb R^d$, write $p(x)=\det(T(x,-))$. If it has real border rank $\le d+k$, there is a real subspace $H\subseteq V$ of codimension at most $k$ on which $p$ is either zero or a product of $d$ real linear forms times a scalar. To prove it, write approximants as sums of $d+k$ real products (pad with zero terms). Kill $k$ of the first-input forms to leave at most $d$ summands. Choose a subsequence of resulting subspaces of constant dimension and converging in the Grassmannian, and identify their bases continuously. The restricted approximating determinant is a scalar times the product of the $d$ remaining real covectors, by the matrix factorization $U\operatorname{diag}(\ell_i(x))V^t$. If the limit is nonzero, use projective compactness: the space of products of $d$ nonzero real linear forms up to scale is the continuous image of a product of real projective spaces, hence closed. This proves the necessity including arbitrary decompositions with unbounded factors. The application below uses only $k=0,1$.

For $\mathbb R^2\times\mathbb C$, the determinant of regular multiplication is $x_1 x_2 (u^2+v^2)$. It does not split into four real linear forms, excluding real border rank four. Two scalar products and the three-real-product formula for complex multiplication attain five.

For $\mathbb C^2$, regular multiplication has determinant $(x_1^2+x_2^2)(x_3^2+x_4^2)$. On *every* real three-dimensional subspace of $\mathbb R^4$, neither projection to the two coordinate planes vanishes (its kernel is only two-dimensional), and at least one projection has rank two (otherwise the subspace has dimension at most two). The determinant on that subspace is therefore nonzero and contains an irreducible positive-semidefinite real rank-two quadratic factor. The irreducibility follows by choosing the independent coordinate forms as variables: $u^2+v^2$ has no real linear factor. Unique factorization rules out a product of four real linear forms. The preceding lemma with $d=4,k=1$ rules out even real border rank five. Six exact terms, three per complex product, give the matching upper bound. No general direct-sum additivity theorem is used. The classical ordinary-rank bound $2\dim A-t(A)$ independently gives the same ordinary ranks, but not by itself the border claims; see [Bläser, 2004](https://doi.org/10.1137/S0097539703438277).

### Evidence and scope

`check_hankel.py` checks the degree-bounded discriminant identity and the two exact signs, then tests every tensor entry for $q=2,\ldots,33$ by direct rational polynomial division independent of the reverse-series formula. `CriticalHankel.lean` checks the seven listed polynomial/clearing identities with Lean 4.37.1. The limiting, integrality-to-rank and real border arguments above are written proofs, not end-to-end Lean. The construction recovers a critical example on the full grid and does not prove the general classifications from the other recovered manuscripts; it does not claim that the determinant restriction method itself is new. The two-error formulation and earlier critical examples are part of the [frozen research snapshot](https://github.com/JA20261201/MATH/tree/8746506d010388153fc7d880f8e5310f402e0250/supplements/unscaled-rank-saving). No universal novelty or priority claim.
