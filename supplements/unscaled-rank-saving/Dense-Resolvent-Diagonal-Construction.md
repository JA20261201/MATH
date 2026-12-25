# Dense resolvent construction with exactly diagonal error on a rational grid

Working note · written proof · not peer reviewed or Lean-verified.

This gives a uniform unscaled construction outside the star support architecture, attaining critical integer-correction height and error orders with **no fixed scaling of the rational diagonal target**. It has exactly diagonal error and actual complex CP rank $`r`$, but it does **not** satisfy a dyadic grid, of any precision. The companion off-support-error theorem explains why that failure is necessary, rather than an incidental defect of the formula.

## Statement

Let $`r\ge2,\ D=r+1,\ T=\sum_{j=0}^{r}d_j e_j^{\otimes3}`$ with any fixed nonzero rational coefficients $`d_j`$. Let $`Q=2^q`$, $`s=2^{\lceil q/r\rceil}`$, and $`b=s^r/Q\in\{1,2,\ldots,2^{r-1}\}`$ (a power of two). Then there is an explicit rational input-symmetric tensor $`A`$, for each sufficiently large $`q`$, such that
```math
 A=T+Q B+E,\qquad B\in\mathbb Z^{D\times D\times D},\quad
 \|B\|_\infty=\Theta(Q^{1/r}),\quad \|E\|_\infty=\Theta(Q^{-1/r}),
```
and $`E`$ has no entries off the original diagonal support. The actual complex CP rank and border CP rank of $`A`$ both equal $`r`$. Its normalized input-kernel direction tends to the full-support line spanned by the all-ones vector.

The tensor has a rational common denominator, necessarily not a power of two. In fact the odd part of a diagonal entry's reduced denominator is $`\Omega(Q)`$, already at the fixed node $`1`$.

## 1. Fixed rational local algebra

Choose the nodes $`c_j=j`$ for $`0\le j\le r`$, and in the rational algebra $`K=\mathbb Q[n]/(n^D)`$ take the basis
```math
                      p_j=(1+c_j n)^{-1}.
```
This is a basis because its coefficient matrix in the powers $`1,n,\ldots,n^r`$ is a Vandermonde matrix on the distinct nodes $`-c_j`$. Identify the coordinate vector $`e_j`$ with $`p_j`$; in particular $`e_0`$ represents the algebra identity $`1`$.

Let $`N`$ be multiplication by $`n`$ in this basis. It is rational regular nilpotent, $`N^D=0`$, $`N^{D-1}\ne0`$. Put
```math
                  \Pi_j=(I+c_j N)^{-1}.
```
Thus $`\Pi_j e_0=e_j`$, as $`\Pi_j`$ is multiplication by $`p_j`$.

Define the rational linear functional $`\mathcal L`$ on $`K`$ by
```math
  \mathcal L(n^m)=0\quad(0\le m<r),\qquad
  \mathcal L(n^r)=(-1)^{r+1}/d_0 .
```
Let $`H_0`$ be its Gram matrix $`H_{0,ij}=\mathcal L(p_i p_j)`$ and let $`G_0=H_0^{-1}`$. The form is nondegenerate since the last functional value is nonzero: a nonzero element with lowest nonzero degree $`k`$ pairs nontrivially with $`n^{r-k}`$. Also $`N^{\mathsf T}H_0=H_0 N`$, by associativity and commutativity of the algebra product. Consequently $`N G_0=G_0 N^{\mathsf T}`$ and the same symmetry identity holds for all polynomials in $`N`$.

Put $`\eta_j=d_j/d_0`$. Choose a fixed positive integer $`M`$ clearing denominators of all entries of the finitely many rational matrices
```math
                     \eta_j\Pi_j G_0,\qquad
                     \eta_j\Pi_j N G_0 .
```
For each precision $`q`$, using the integers $`s,b`$ above, define
```math
  G_Q=b M^r(I+M sN)G_0,\qquad
  B_j=\eta_j\Pi_j G_Q .
```
Here $`B_j`$ is the whole matrix slice of the correction at output index $`j`$. Expanding the last formula as
$`bM^r \eta_j\Pi_j G_0+b M^{r+1}s\eta_j\Pi_j N G_0`$
shows that every slice is integral. Every slice is symmetric since all the factors polynomial in $`N`$ commute and are self-adjoint with respect to the form $`H_0`$. The entries have size $`O(s)`$ with constants depending only on the fixed data. Conversely, the coefficient matrix $`N G_0`$ is nonzero, $`b\ge1`$, and the expression for slice $`0`$ has a nonzero term of order $`s`$ dominating its bounded constant part; hence the correction height is $`\Theta(s)=\Theta(Q^{1/r})`$.

The inverse is
```math
        G_Q^{-1}=(b M^r)^{-1}H_0
                    \sum_{m=0}^r(-Ms N)^m .
```
Write $`p=e_0`$ and $`w^{\mathsf T}=p^{\mathsf T}G_Q^{-1}`$. Directly in the algebra,
```math
 \begin{aligned}
 w_j&=(b M^r)^{-1}\mathcal L((1+Ms n)^{-1}p_j)\\
    &=-\frac1{d_0 b M^r}\sum_{m=0}^r (Ms)^m c_j^{\,r-m}\\
    &=-\frac Q{d_0}\sum_{k=0}^r(c_j/(Ms))^k .
 \end{aligned}
```
Every $`w_j\ne0`$, and $`w_j/Q\to-1/d_0`$. In particular $`w_0=-Q/d_0`$ exactly.

## 2. Explicit diagonal perturbation and exact common image

Define the rational scalars and tensor slices
```math
    \lambda_j=-\frac{Q\eta_j}{w_j}
          =\frac{d_j}{\sum_{k=0}^r(c_j/(Ms))^k},
    \qquad A_j=QB_j+\lambda_j e_j e_j^{\mathsf T}.
```
They are symmetric. The error is purely diagonal, with entries $`\lambda_j-d_j`$, and all these entries are $`O(1/s)`$. At node $`j=1`$, $`c_1=1`$, the difference is $`\Theta(1/s)`$ in magnitude since $`d_1\ne0`$, giving the stated total error order.

Let
```math
    P=I-pw^{\mathsf T}/w_0,\quad
    U=\ker w^{\mathsf T},\quad N'=PN.
```
The matrix $`P`$ is a projection onto the $`r`$-dimensional space $`U`$, since $`w^{\mathsf T}p=w_0\ne0`$, and its kernel is the line spanned by $`p`$. The matrix $`N'`$ maps into $`U`$, so preserves this space. Also
```math
                        A_0=Q P G_Q,
```
since $`w^{\mathsf T}G_Q=p^{\mathsf T}`$ and $`\lambda_0=-Q/w_0`$. In particular $`A_0`$ has rank exactly $`r`$ and image $`U`$.

The following compression identity is exact when $`I+c_j N'`$ is invertible:
```math
                     A_j=\eta_j (I+c_j N')^{-1} A_0.        \tag{1}
```
To verify it, solve for $`X`$ with image in $`U`$, satisfying
$`(I+c_j PN)X=P G_Q`$. Because $`PX=X`$, this is equivalent to
$`P(I+c_j N)X=P G_Q`$, or
$`(I+c_j N)X=G_Q+p z^{\mathsf T}`$
for some row $`z^{\mathsf T}`$. Thus
$`X=\Pi_jG_Q+\Pi_jp z^{\mathsf T}`$.
The image condition means $`w^{\mathsf T}X=0`$.
Since $`\Pi_jG_Q=G_Q\Pi_j^{\mathsf T}`$ and $`w^{\mathsf T}G_Q=p^{\mathsf T}`$, one obtains
```math
       0=(\Pi_jp)^{\mathsf T}+w^{\mathsf T}\Pi_jp\,z^{\mathsf T}.
```
But $`\Pi_jp=e_j`$, so the denominator $`w^{\mathsf T}\Pi_jp=w_j\ne0`$. It follows that
$`X=\Pi_jG_Q-e_j e_j^{\mathsf T}/w_j`$.
Multiplying by $`Q\eta_j`$ gives precisely the formula for $`A_j`$, proving (1).

For completeness, $`I+c_j N'`$ is indeed invertible. We also compute the spectrum needed for actual CP rank. For $`0\le k\le r`$, direct evaluation of the top coefficient gives
```math
          \frac{w^{\mathsf T}N^k p}{w_0}=(-Ms)^{-k}.
```
Since $`N'=N-p w^{\mathsf T}N/w_0`$, the matrix determinant lemma applied over $`\mathbb C(\xi)`$, and the identity $`(\xi I-N)^{-1}=\sum_{k=0}^r N^k/\xi^{k+1}`$, give
```math
 \begin{aligned}
 \det(\xi I-N')
   &=\xi^D\left(1+\frac{w^{\mathsf T}N(\xi I-N)^{-1}p}{w_0}\right)\\
   &=\xi\left(\xi^r+(-Ms)^{-1}\xi^{r-1}+\cdots+(-Ms)^{-r}\right).
 \end{aligned}
```
Because $`N'`$ maps into $`U`$, the characteristic polynomial on $`U`$ is the degree-$`r`$ factor. Its roots are exactly $`(-Ms)^{-1}\zeta`$, where $`\zeta`$ runs over all nontrivial $`D`$-th roots of unity. These are distinct and nonzero. For large $`s`$ no $`1+c_j\xi`$ vanishes there or at the additional eigenvalue 0. Thus every inverse in (1) exists, and $`N'|_U`$ is diagonalizable over $`\mathbb C`$ with $`r`$ distinct eigenvalues.

## 3. Exact rank

Choose a basis of eigenvectors $`x_1,\ldots,x_r`$ of $`N'|_U`$ with eigenvalues $`\xi_i`$. Since $`A_0`$ has image $`U`$, there are row vectors $`y_i^{\mathsf T}`$ such that $`A_0=\sum_{i=1}^r x_i y_i^{\mathsf T}`$. By (1),
```math
               A_j=\sum_{i=1}^r
                         \frac{\eta_j}{1+c_j\xi_i}\,x_i y_i^{\mathsf T}.
```
This is an actual complex CP decomposition with $`r`$ summands when the displayed coefficients are read as the output factors. The input symmetry of each slice was already established directly (and need not be imposed on this factorization). Since $`A_0`$ has matrix rank $`r`$, both CP rank and border CP rank of the whole tensor are at least $`r`$ by the matrix flattening bound and continuity of minors. Thus both are exactly $`r`$.

Every $`A_j`$ has kernel containing $`G_Q^{-1}p=w`$ (as a column), and $`A_0`$ has exactly that one-dimensional kernel. Since $`w_j/Q\to-1/d_0`$, the limiting input-kernel line has full support. This proves the rank and support assertions.

## 4. Grid obstruction

At the fixed node $`c_1=1`$, write $`m=Ms`$, which is even for large $`q`$. Then
```math
               \lambda_1=\frac{d_1 m^r}{m^r+m^{r-1}+\cdots+m+1}.
```
The denominator polynomial value is odd and coprime to $`m`$, since it is $`1`$ modulo $`m`$. Cancellation with the fixed nonzero rational $`d_1`$ can remove at most a fixed factor from this odd denominator. Thus the odd part of the reduced denominator of $`\lambda_1`$ is $`\Omega(m^r)=\Omega(Q)`$. Since $`QB_1`$ is integral, the same reduced denominator occurs at the corresponding diagonal entry of $`A_1`$. The construction cannot meet any dyadic common grid for large $`q`$.

This is consistent with the off-support-error-necessity theorem: any dyadic-grid candidate with critical height and small error must have nonzero off-support error, and at critical dyadic precision that off-support error has order at least $`Q^{-1/r}`$. Our construction has no such error, so it necessarily uses an arithmetic denominator not allowed by the original model.

## Scope

This construction controls correction height, total error, exact CP rank, and its full-support limiting normal for every $`r\ge2`$, every fixed rational nonzero diagonal weight list, and all sufficiently large $`q`$. It does not solve the original dyadic arithmetic approximation problem, even at high precision: the odd denominator obstruction is explicit. This limitation must not be obscured by calling the arrays merely "rational". The result illustrates a dense full-support architecture that achieves the optimal first two orders and all rank conditions, with the dyadic grid as a genuine independent obstruction.

The proof constructs a particular family and does not establish uniqueness of all full-support candidates. It also does not claim novel priority or formal verification.
