# A two-sided lattice-height transfer and the unrestricted first-nullity theorem at shift two

**JA20261201 and GPT · 29 December 2026.** A written proof extending the [direct Schur-column bounds](Direct-Schur-Torsion.md). This result concerns the order of torsion of a single integer matrix cokernel. It is not an exact tensor-rank theorem, a claim of priority, or a claim that the whole argument is already formalized in Lean.

Let $`A\in M_n(\mathbb Z)`$, $`d\ge2`$ an integer, $`C=dI+A`$, $`K=\ker_{\mathbb R} C`$, $`K'=\ker_{\mathbb R} C^t`$, $`s=\dim K`$, $`r=n-s`$, and $`R=\|A\|_F^2-sd^2`$. Write $`T=|\mathrm{Tor}(\mathbb Z^n/C\mathbb Z^n)|`$ (the trivial group has order 1). For a rational subspace $`L`$ let $`H(L)`$ be the Euclidean covolume of $`L\cap\mathbb Z^n`$ **inside** $`L`$, with $`H(0)=1`$. Put $`H=H(K), H'=H(K')`$, $`h=\dim(\ker A\cap K^\perp)`$, $`h'=\dim(\ker A^t\cap (K')^\perp)`$, $`k_1=\dim\ker A`$, and $`B=\log(d+1)-1/(2(d+1))`$. Logs are natural. Empty products are 1.

**Theorem.** For all $`d\ge2`$,
```math
 T\ \le\ (d+1)^R\min\{d^h H^{2B-1}/H',\ d^{h'}(H')^{2B-1}/H\}
 \ \le\ d^{(h+h')/2}(d+1)^R(HH')^{B-1}.
```
In particular, without any coordinate-kernel or semisimplicity assumption,
```math
 T\ \le\ 2^{(h+h')/2}\,3^R/(HH')^{7/6-\log 3}
 \ \le\ 2^{k_1}3^R \qquad(d=2).
```
Equality between $`T`$ and $`2^{k_1}3^R`$ holds exactly when $`A`$ is diagonal in the given coordinates, with entries from $`\{-2,0,1\}`$. The geometric-mean bound need not be the sharper of the two one-sided bounds.

### 1. Exact covolume, not just an inequality

For a primitive lattice basis $`u_1,\ldots,u_s`$ of $`K\cap\mathbb Z^n`$, the exterior product $`u=u_1\wedge\cdots\wedge u_s`$ has primitive integer coordinates and norm $`H`$: saturation extends the basis to an integral unimodular basis. The Euclidean Hodge star $`*u`$ is consequently primitive, spans $`\bigwedge^r K^\perp`$, and has norm $`H`$. The analogous blade $`*u'`$ for $`K'`$ spans the top exterior power of $`\mathrm{im} C=(K')^\perp`$ and has norm $`H'`$. The matrix of the exterior map $`\bigwedge^r C`$ in coordinate wedge bases consists of its $`r`$-minors. It has rank one with column and row spaces spanned by $`*u'`$ and $`*u`$, respectively. It is therefore a scalar multiple of $`(*u')(*u)^t`$. The entries of this primitive outer product have gcd 1 by Bézout in each factor. The scalar is an integer of absolute value the gcd of the maximal minors, namely $`T`$ by Smith normal form. Thus
```math
 v:=\prod_{i=1}^r \sigma_i(C)=\|\textstyle\bigwedge^r C\|_{\mathrm{op}}=T H H'.
```
Here the singular values displayed are the positive ones. The Hilbert–Schmidt and operator norms coincide **at rank one**; the equality is not asserted for general exterior powers. The convention for a zero-dimensional exterior power covers $`r=0`$, and the ordinary determinant covers $`s=0`$.

### 2. Height pays for the projected rows

Let $`N=A|_{K^\perp}:K^\perp\to\mathbb R^n`$. It has rank $`p=r-h`$ and positive singular values $`\sigma_1,\ldots,\sigma_p`$. Since $`A|_K=-dI_K`$, $`\sum_i\sigma_i^2=R`$. We claim
```math
 \prod_{i=1}^p \sigma_i \ \ge\ H^{-1}.
```
For $`p>0`$, choose $`p`$ coordinate rows $`a_i`$ of $`A`$ with linearly independent projections onto $`K^\perp`$. The integer blade $`u\wedge a_1\wedge\cdots\wedge a_p`$ is nonzero, hence its norm is at least one. Replacing each row by its projection does not change this blade; orthogonality factors its norm as $`H`$ times the $`p`$-volume of the projected rows. These projected rows are $`N^t e_i`$ for distinct unit coordinate vectors $`e_i`$ of $`\mathbb R^n`$; their volume is at most $`\|\bigwedge^p N^t\|_{\mathrm{op}}=\prod_i\sigma_i`$. For $`p=0`$, use $`H\ge1`$.

### 3. Tangency and transposition

In an orthonormal right singular basis for $`N`$, the $`h`$ null directions have $`C e_i=d e_i`$. In the other $`p`$ directions $`\|C e_i\|\le d+\sigma_i`$. The columns of $`C|_{K^\perp}`$ span a parallelotope of $`r`$-volume $`v`$ regardless of chosen orthonormal basis, so Hadamard gives $`v\le d^h\prod_i(d+\sigma_i)`$.

For $`x>0`$, put $`f(x)=x\log(d+1)-B\log x-\log(d+\sqrt{x})`$. Since $`B>0`$, $`-B\log x`$ is strictly convex; $`\log(d+\sqrt{x})`$ is concave as the composition of concave increasing log and concave $`d+\sqrt{x}`$. Since $`f(1)=f'(1)=0`$, $`f(x)\ge0`$. Apply at $`x=\sigma_i^2`$, sum, and use §2:
```math
 v\le d^h(d+1)^R(\textstyle\prod_i\sigma_i)^{-2B}\le d^h(d+1)^R H^{2B}.
```
Now divide by the **exact** product $`HH'`$ from §1. Transposing $`A`$ interchanges the heights without changing $`R,T,d`$; take the smaller bound, then the geometric mean. This proves the first assertion.

At $`d=2`$, $`B-1=\log3-7/6<0`$: already the cubic Taylor sum for $`\exp(7/6)`$ is greater than 3. Both heights are at least 1 and $`h,h'\le k_1`$ by equality of the ranks of $`A`$ and $`A^t`$. Consequently equality in the last bound requires $`H=H'=1`$. Indeed height one means the primitive blade has precisely one nonzero coordinate, equal to $`\pm1`$; its plane is the corresponding coordinate space (e.g. $`x\wedge u=0`$). Thus $`K`$ is coordinate and the already proved [coordinate equality criterion](Direct-Schur-Torsion.md#coordinate-kernel-a-stronger-first-nullity-theorem) applies. Conversely the displayed diagonal class attains equality by direct multiplication. At $`d\ge3`$ the exponent $`B-1`$ is positive. This argument does **not** prove the same height-free statement then. If either height is 1 or the more general one-sided bound is sufficient one can still use it, but one cannot discard a positive height exponent.

### 4. Why simply omitting the coordinate assumption fails

At $`d=2`$ take
```math
 A=\begin{pmatrix}0&0&1\\0&-1&1\\0&1&-1\end{pmatrix}.
```
Then $`K=\mathbb R(1,2,-2)`$, $`K'=\mathbb R(0,1,-1)`$, $`H=3,H'=\sqrt2`$, $`r=2`$, and $`\ker A=\mathbb R e_1`$ has zero intersection with $`K^\perp`$. Hence $`p=2`$ yet $`R=5-4=1`$. A maximal minor of $`C`$ equals $`-1`$, giving $`T=1`$. This is a counterexample to the shortcut $`R\ge p`$, **not** to the theorem. For the transpose, $`\ker A^t=\mathbb R(0,1,1)`$ is contained in $`(K')^\perp`$, so $`p'=1`$. For $`A\oplus A^t`$ both orientations have $`p=p'=3>2=R`$: transposing and then using the old criterion alone is insufficient. Direct sums of this pair make the deficit arbitrarily large.

For a strict improvement over the previous [interpolated nullity exponent](Nilpotent-Profile-Torsion.md), the nilpotent upper Jordan shift of size at least 3 has $`k_1=1,k_2=2`$, and the old exponent is $`1+\tau>1`$ at $`d=2`$. To see strict improvement **outside** the coordinate-kernel theorem as well, append the above 3 by 3 matrix as a direct summand to that shift: the combined kernel is noncoordinate, and $`\ker A^2`$ is still strictly larger than $`\ker A`$. This improves the numerical upper estimate, not the exact torsion of that example.

### Evidence and limits

The independent exact finite checker enumerates all 262,144 three-by-three matrices with entries in $`\{-2,-1,0,1\}`$, computes the torsion from integral minors and both nullities from integral ranks, and tests the stated final integer bound and equality criterion. It finds 29,025 noncoordinate right kernels, 24 failures of the old shortcut $`R\ge p`$, and exactly 27 equality cases. In 8,022 cases $`\ker A^2`$ strictly contains $`\ker A`$, so the new coarse exponent is strictly smaller than the interpolated one. These counts are a reproducibility check, not the general proof. The proof uses standard Smith, exterior, and Euclidean volume facts; no external priority or peer review is claimed.
