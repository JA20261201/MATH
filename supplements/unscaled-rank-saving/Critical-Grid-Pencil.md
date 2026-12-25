# Exact polynomial-pencil constraints at the critical dyadic grid

Working note · written proof · not peer reviewed · not Lean-verified.

This extends the integer unfolding normal form by incorporating the grid, without imposing full support of the normal, rational input factors, or a support graph. It also gives a separate necessary condition for actual or complex border CP rank. It is not yet an impossibility theorem or an optimal-grid construction.

## Setup

Fix $`r\ge2,\ D=r+1,\ T=\sum_{i=1}^D d_i e_i^{\otimes3}`$`with every fixed`$`d_i\in\mathbb Q\setminus\{0\}`$. Suppose a sequence of input-symmetric real arrays satisfies


```math
A=T+QB+E,\quad B\in\mathbb Z^{D\times D\times D},\qquad
 \|B\|_\infty=O(t),\quad\|E\|_\infty=O(t^{-1}),\quad
 t=Q^{1/r},\quad Q=2^q\longrightarrow\infty,
```

and its first unfolding has rank at most $`r`$`. Assume in addition that`$`PA`$`is integral for a dyadic`$`P\asymp t^2`$`. This is enough to study the desired upper bound`$`p\le 2q/r+O(1)`$`: if necessary, increase`$`P`$`to reach the lower bound in this order relation. Multiplying`$`P`$`by a fixed integer clearing the`$`d_i`$`denominators, and continuing to call the resulting integer`$`P`$, preserves the orders and makes


```math
K=PE\in\mathbb Z^{D\times D\times D},
        \qquad \|K\|_\infty=O(t),
        \qquad z=PQ\in\mathbb Z,\quad z\asymp t^{r+2}.
```


The integrality of powers of two is used here only through integer $`P,Q`$ with the specified orders. The theorem also applies to other such growing integer moduli.

Let $`R_B,R_K`$`be the rows of the respective first unfoldings indexed by`$`(j,k)`$`with`$`j\ne k`$`. Write`$`B_d,K_d`$`for the stacks of their`$`D`$`diagonal-index rows`$`(j,j)`$`. Define polynomial matrices over`$`\mathbb Z[Z]`$ by


```math
R(Z)=Z R_B+R_K,\qquad
    D(Z)=Z B_d+P\,\mathrm{diag}(d_i)+K_d .
```


At $`Z=z`$`the stack of`$`R(z)`$`and`$`D(z)`$`is the first unfolding of`$`PA`$`, hence has rank at most`$`r`$.

## Theorem 1: exact finite pencil structure

For sufficiently large $`Q`$, the following statements hold. Row subsets have their original fixed order.

1. The pencil $`R(Z)`$`has rank exactly`$`r`$`over`$`\mathbb Q(Z)`$`; every full`$`D\times D`$`minor is the zero polynomial. Its actual value`$`R(z)`$`also has rank exactly`$`r`$.
2. For every ordered $`r`$`-row subset`$`I`$`of the off-diagonal rows, let`$`v_I(Z)`$`be the signed vector of cofactors of the`$`r\times D`$ submatrix, with conventional alternating signs. Then

```math
R(Z)v_I(Z)=0,\qquad
        D(Z)v_I(Z)=(Z-z)\,g_I(Z)
```

   identically over $`\mathbb Z[Z]`$`, where`$`g_I`$`is a vector polynomial of degree at most`$`r`$`with integer coefficients uniformly bounded in`$`Q`$`. The cofactor polynomials have degree at most`$`r`$`and coefficients`$`O(Q)`$.
3. All the integer polynomials $`g_I`$ can thus be fixed simultaneously on a subsequence, with at least one nonzero. On this subsequence, coefficientwise,

```math
\frac{v_I(Z)}Q=-\mathrm{diag}(d_i)^{-1}g_I(Z)+O(t^{-1}).
```

   In particular the limiting polynomial normals have only finitely many possibilities, all rational, for fixed budget constants.
4. On the same subsequence, shrink away a finite prefix if needed. The column space of $`R(Z)`$`over`$`\mathbb Q(Z)`$`is a fixed rational-function`$`r`$-plane. The line

```math
\ker_{\mathbb Q(Z)}(R(Z)D(Z)^{-1})
```

   is a fixed rational-function line spanned by any nonzero $`g_I(Z)`$`. Every complex finite parameter`$`Z_0`$`for which`$`\mathrm{rank}_{\mathbb C} R(Z_0)<r`$`belongs to the fixed finite common zero set of the components of all`$`g_I`$. There may be no such parameters; containment rather than equality is asserted.

These conclusions concern the actual integer coefficients throughout the precision sequence. They do not assert that an arbitrary limiting rational-function plane or polynomial normal can be lifted to a feasible tensor.

### Preliminary coefficient lemma

If an integer polynomial of bounded degree has coefficients of absolute value less than a positive integer $`z`$`, and is zero at`$`z`$`, the polynomial is identically zero. Indeed reduction modulo`$`z`$`forces its constant coefficient to vanish; dividing by`$`Z`$ repeats the argument.

More generally, if coefficients are bounded by $`Cz`$`for fixed`$`C`$`and the polynomial is zero at`$`z`$`, its quotient by the monic linear factor`$`Z-z`$`has integer coefficients uniformly bounded for`$`z\ge2`$`. Write the coefficients of the original polynomial as`$`c_j`$`, and those of the quotient as`$`b_j`$`. Then`$`b_0=-c_0/z`$`and`$`b_j=(b_{j-1}-c_j)/z`$`; induction gives`$`|b_j|\le 2C`$. Apply this coefficientwise to vector or matrix polynomials. The zero polynomial is allowed.

### Proof of Theorem 1

The previous critical-height normal-form lemma applies to $`B`$`alone and the first unfolding of`$`A`$`:`$`R_B`$`has rank exactly`$`r`$`, and any independent selection of`$`r`$`of its rows has all`$`r`$`positive singular values of order`$`t`$`. The norm of its signed maximal-cofactor vector is of order`$`t^r=Q`$`. For clarity, this estimate uses the integer determinant bound with a real unit input kernel vector`$`u`$`of`$`A`$`:`$`R_Bu=O(1/(Qt))`$`,`$`B_du=O(1/Q)`$`. The off-diagonal stack has rank at most`$`r`$`by expanding its full minors along`$`u`$`; adjoining one diagonal row corresponding to a coordinate with`$`|u_i|\ge1/\sqrt D`$`gives a full rank matrix by the projected-kernel singular-value estimate in that lemma. Expansion of the nonzero integer minor made of independent off-diagonal rows plus that diagonal row forces the cofactor product to be`$`\asymp Q`$`, hence all their positive singular values are`$`\asymp t`$. These arguments require neither a CP factorization nor a grid.

Each full $`D`$`-minor of`$`R(Z)`$`is an integer polynomial, of degree at most`$`D`$`, all coefficients`$`O(t^D)=O(t^{r+1})`$`. It vanishes at`$`Z=z`$`, since`$`R(z)`$`is a row submatrix of the rank-at-most-`$`r`$`first unfolding of`$`PA`$`. Since`$`z\asymp t^{r+2}`$`, the first coefficient lemma says that every such minor is identically zero. Rank at least`$`r`$`follows from the leading coefficients: independent`$`r`$`rows of`$`R_B`$`have a nonzero maximal minor. Further, on such a row selection`$`R(z)/z`$`differs from`$`R_B`$`by an operator of size`$`O(t/z)`$`; the positive singular values of those rows of`$`R_B`$`are bounded below by`$`ct`$`. Thus the selected rows at`$`Z=z`$`are independent for large`$`Q`$`. This proves assertion 1 and also ensures the actual first unfolding of`$`A`$`has exactly rank`$`r`$.

For each $`I`$`,`$`v_I`$`is an integer polynomial vector, of degree at most`$`r`$`and coefficients`$`O(t^r)=O(Q)`$`, by the determinant formula. Its contraction with a row of`$`R(Z)`$`is, up to sign, a full minor (or zero when the row repeats); hence`$`R(Z)v_I(Z)=0`$`. Each component of`$`D(Z)v_I(Z)`$`is similarly a full determinant of the selected`$`r`$`rows plus one diagonal-index row. It vanishes at`$`z`$, even if the selected rows happen to be dependent there. Its polynomial coefficients are bounded by a constant times

```math
tQ + P Q = O(PQ)=O(z).
```

The second coefficient lemma gives the exact quotient $`g_I`$`with degree at most`$`r`$ and bounded integer coefficients. This proves assertion 2, including the case of identically zero cofactors.

There are finitely many row-subset indices and finitely many bounded tuples of integer coefficients. Fix all $`g_I`$ on a subsequence. Rewrite the exact identity as

```math
\mathrm{diag}(d_i)\frac{v_I(Z)}Q
       +\frac{(Z B_d+K_d)v_I(Z)}{PQ}
         =\left(\frac Zz-1\right)g_I(Z).
```

The second term on the left has coefficients $`O(t/P)=O(1/t)`$`; the coefficients of`$`Zg_I/z`$`also tend to zero at least that fast. Inverting the fixed diagonal matrix proves the coefficientwise convergence with the stated error. Fix a row subset`$`I_0`$`which consists of independent rows of`$`R_B`$`infinitely often. Its leading cofactor at`$`Z^r`$`has norm`$`\asymp Q`$`. On such a subsequence`$`g_{I_0}`$`is nonzero; otherwise its normalized leading cofactor would tend to zero. Alternatively`$`D(0)`$ is invertible for large precision, giving the same nonvanishing by the exact polynomial identity. This proves assertion 3.

The matrix $`D(0)=P\mathrm{diag}(d_i)+K_d`$`is invertible for large`$`Q`$`, since`$`K_d/P=O(1/t)`$`and`$`\mathrm{diag}(d_i)`$`is invertible. Therefore`$`D(Z)`$`has an inverse over`$`\mathbb Q(Z)`$`. The common kernel line of the rank-`$`r`$`matrix`$`R(Z)`$`contains all`$`v_I(Z)`$`, and one of them is nonzero; multiplication by the invertible`$`D(Z)/(Z-z)`$`identifies this line with the common line spanned by the fixed, nonzero`$`g_{I_0}`$`. Thus`$`R(Z)D(Z)^{-1}`$ has exactly the fixed kernel line stated.

Also $`v_I(Z)=\lambda_I(Z)v_{I_0}(Z)`$`, with any zero cofactor vector having ratio zero. The equality`$`D(Z)v_I(Z)=(Z-z)g_I(Z)`$`then implies`$`g_I(Z)=\lambda_I(Z)g_{I_0}(Z)`$`. Since`$`g_{I_0}\ne0`$`, all`$`\lambda_I`$`are fixed rational functions on the subsequence. Choose a coordinate`$`j_0`$`of`$`g_{I_0}`$`that is not the zero polynomial; by the coefficientwise limit, the corresponding coordinate of`$`v_{I_0}`$`is not identically zero for sufficiently large`$`Q`$`. Delete column`$`j_0`$`of`$`R(Z)`$`. The resulting`$`r`$`-column matrix has full column rank and spans the same image as`$`R(Z)`$`. Its maximal minors, with corresponding ordered row subsets`$`I`$`, equal (up to the same sign) the`$`j_0`$`-coordinates of`$`v_I`$`. Their ratios to the`$`I_0`$`minor are the fixed`$`\lambda_I(Z)`$`. These ratios determine the column space over`$`\mathbb Q(Z)`$`, by the Cramer row-replacement formula, proving its exact independence of`$`Q`$.

Finally if $`\mathrm{rank}R(Z_0)<r`$`, every cofactor`$`v_I(Z_0)`$`vanishes. At`$`Z_0\ne z`$`the exact identity implies`$`g_I(Z_0)=0`$`for every`$`I`$`. At`$`Z_0=z`$`rank is`$`r`$`by assertion 1, so it is not an exception. Since at least one of the fixed`$`g_I`$ is nonzero, their common zero set is finite. This proves assertion 4.

## Theorem 2: additional CP-rank polynomial constraints

Suppose the same tensors have actual or complex border CP rank at most $`r`$`. For each distinct pair of indices`$`a,b`$`, restrict each matrix slice (output index fixed) to rows indexed by`$`[D]\setminus\{a\}`$`in its first input and columns indexed by`$`[D]\setminus\{b\}`$`in its second input. Thus the slice matrices are`$`r\times r`$`. For each output`$`j`$ let

```math
L_j(Z)=(ZB_j+K_j)|_{[D]\setminus\{a\},\, [D]\setminus\{b\}} .
```

Here $`B_j`$`and`$`K_j`$`denote the whole matrix slices. For each`$`\ell\notin\{a,b\}`$`let`$`E_\ell`$`be the matrix with its single 1 at the surviving`$`(\ell,\ell)`$ position (in the indicated, possibly different, row and column order). Define the matrix polynomial

```math
S_{ab,\ell}(Z)=
   L_a(Z)\mathrm{adj}(L_\ell(Z)+P d_\ell E_\ell)L_b(Z)
   -L_b(Z)\mathrm{adj}(L_\ell(Z)+P d_\ell E_\ell)L_a(Z).
```

Then there is an exact identity

```math
S_{ab,\ell}(Z)=(Z-z) G_{ab,\ell}(Z)
```

where every entry of $`G_{ab,\ell}`$`is an integer polynomial of degree at most`$`r`$`and uniformly bounded coefficients. There are only finitely many tuples of such quotient polynomials, simultaneously with the`$`g_I`$ of Theorem 1. They can all be fixed on further subsequences.

In particular take a subsequence on which $`B/t\to B_*`$`and`$`K/t\to K_*`$`in the finite-dimensional tensor space. Write`$`L_j^*(Z)`$`for the corresponding limiting restricted pencil and`$`\mathscr D_{\ell}(M)`$`for the coefficient of`$`s`$`in`$`\mathrm{adj}(M+sE_\ell)`$. Then the exact rational-polynomial-valued necessary condition on the real limits is

```math
d_\ell\left[
 L_a^*(Z)\mathscr D_\ell(L_\ell^*(Z))L_b^*(Z)
      -L_b^*(Z)\mathscr D_\ell(L_\ell^*(Z))L_a^*(Z)
 \right] = -G_{ab,\ell}(Z).
```

In particular the coefficients on the left are integers of bounded size, rather than arbitrary real parameters. This condition can hold trivially at some limits; it is not claimed sufficient, or nonzero universally.

### Proof of Theorem 2

For any tensor of complex CP rank at most $`r`$`, its restricted`$`r\times r`$`slices`$`M_j`$ satisfy the polynomial Strassen commutator identity

```math
M_a\mathrm{adj}(M_\ell)M_b
              -M_b\mathrm{adj}(M_\ell)M_a=0 .
```

To verify it directly, write a rank-at-most-$`r`$`decomposition padded to`$`r`$`terms. The restricted slices have the form`$`U D_j V^{\mathsf T}`$`, where`$`U,V`$`are`$`r\times r`$`input-factor matrices and all`$`D_j`$`are diagonal. If`$`U,V,D_\ell`$ are invertible, replace the adjugate by determinant times inverse; the identity is just commutativity of diagonal matrices. The entries of the commutator are polynomials in the factors, so vanishing on the dense open set of invertible factors proves the identity for all padded decompositions. By continuity it holds also on their complex border-rank closure.

Apply it to $`PA`$`at`$`Z=z`$`. In the restricted slice`$`a`$`the target is zero because row`$`a`$`was deleted; in slice`$`b`$`it is zero because column`$`b`$`was deleted. Slice`$`\ell\notin\{a,b\}`$`contains exactly the one target entry`$`P d_\ell`$`; hence the identity says`$`S_{ab,\ell}(z)=0`$.

The adjugate of a rank-one update is affine in the update scalar: each cofactor is a determinant of an updated submatrix, and multilinearity shows that all terms with at least two rank-one columns vanish. Consequently

```math
S_{ab,\ell}(Z)=S^{(0)}(Z)+P d_\ell S^{(1)}(Z),\qquad
 S^{(1)}= L_a\mathscr D_\ell(L_\ell)L_b
             -L_b\mathscr D_\ell(L_\ell)L_a .
```

The entries of $`\mathrm{adj}(L_\ell)`$`have degree at most`$`r-1`$`in`$`Z`$`and coefficients`$`O(t^{r-1})`$`. Those of`$`\mathscr D_\ell(L_\ell)`$`have degree at most`$`r-2`$`and coefficients`$`O(t^{r-2})`$`(for`$`r=2`$`, degree zero). Both outer pencil factors have degree at most 1 and coefficients`$`O(t)`$`. Thus`$`S^{(0)}`$`has degree at most`$`r+1`$`and coefficients`$`O(t^{r+1})`$`;`$`S^{(1)}`$`has degree at most`$`r`$`and coefficients`$`O(t^r)=O(Q)`$`. Since`$`P d_\ell`$`is integral, each polynomial in`$`S_{ab,\ell}`$`is integral and its coefficients are`$`O(t^{r+1}+P t^r)=O(z)`$. The second coefficient lemma proves the exact division and bounded integer quotients.

Pass to a subsequence fixing all quotient coefficients. Divide the identity by $`z=PQ`$`. The coefficients of`$`S^{(0)}/z`$`tend to zero, since`$`t^{r+1}/(PQ)=O(t/P)=O(1/t)`$`. Homogeneity of the derivative-adjugate expression of total degree`$`r`$`in the three pencil matrices gives coefficientwise convergence of`$`S^{(1)}/Q=S^{(1)}/t^r`$`to the analogous expression for`$`L_j^*`$`. The quotient side becomes`$`(Z/z-1)G_{ab,\ell}(Z)`$`, converging coefficientwise to`$`-G_{ab,\ell}(Z)`$. This proves the additional necessary condition.

## Scope

- Theorem 1 applies to every proper-support or full-support limit and even to arrays with only the first unfolding rank bound. It provides an exact polynomial-pencil reduction at critical dyadic grid and height, beyond the prior rational limiting line result.
- Theorem 2 adds constraints from the CP or border-CP rank hypothesis. It does not use rationality, sparsity or bounded heights of individual decomposition factors.
- There is no conclusion yet that all such finite pencil data are inconsistent for unscaled dyadic-unit weights and $`r\ge4`$, nor an existence claim for data satisfying the necessary conditions.
- The previous full-support local-algebra normal form may be combined with these conditions to restrict possible limits further; proper support requires separate analysis.
- The number of possible bounded-coefficient data is finite for fixed constants and weights but the argument does not furnish a practical universal bound independent of those constants. It is not a finite computational proof of the original unscaled conjecture.
