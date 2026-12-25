# Off-support error is necessary at the critical dyadic grid

Working note · written proof · not peer reviewed or Lean-verified.

This gives a lower bound specifically on error outside the diagonal support, not simply a lower bound on the total error. It works for proper-support and full-support limiting kernel directions and does not require CP factorization or rationality of decomposition factors.

## Statement

Let $`r\ge2`$, $`D=r+1`$, $`T=\sum_{i=1}^D d_i e_i^{\otimes3}`$ for fixed $`d_i\in\mathbb Q\setminus\{0\}`$, $`Q=2^q`$, $`t=Q^{1/r}`$. Let $`A=T+QB+E`$ be real and symmetric in its first two inputs, with first unfolding rank at most $`r`$. Fix positive budget constants and suppose
```math
 B\in\mathbb Z^{D\times D\times D},
 \qquad \|B\|_\infty\le C_B t,\qquad
 \|E\|_\infty\le C_E/t.
```
For large $`Q`$, define the off-support error norm
```math
 \varepsilon_{\rm off}=\max_{\text{not all of }i,j,k\text{ equal}} |E_{ijk}|.
```

1. **Even without a critical upper grid bound**, if some dyadic integer $`P_0=2^p`$ makes $`P_0 A`$ integral, $`\varepsilon_{\rm off}=0`$ is impossible for all sufficiently large $`Q`$.
2. **At the critical grid**, if $`P_0 A`$ is integral with $`P_0=2^p\le C_P t^2`$, then
   ```math
                       \varepsilon_{\rm off}\ \ge\ c/t
   ```
   for a positive constant $`c`$ depending only on the fixed target, dimension and budgets, for all sufficiently large $`Q`$ for which such a tensor exists.

Consequently critical-optimal dyadic-grid approximations cannot concentrate their small rounding error arbitrarily well on the original diagonal support: a non-negligible error of order $`Q^{-1/r}`$ must occur elsewhere. The theorem does not say that the admissible off-support error with this order is impossible.

The statement is invariant up to fixed constants and a constant grid-exponent shift under coordinate changes that preserve the model and first-two-input symmetry, with fixed dyadic entries and dyadic inverse, such as a Walsh change of basis. In the corresponding Walsh-coordinate model it concerns support outside the diagonal tensor, not the coordinate support of the original XOR table.

## 1. The row-lattice lower bound

We use the critical-height integer unfolding estimate from the preceding normal-form note. For precision it can be recalled as follows. Let $`R_B`$ be the integer matrix made from the rows $`B(-,e_j,e_k)`$ with $`j\ne k`$. Then for all sufficiently large $`Q`$, $`R_B`$ has rank exactly $`r`$, and a primitive integer kernel vector $`v`$ has $`\|v\|\asymp Q`$. Choose any independent $`r`$ rows $`R_0`$ of $`R_B`$. Its $`r`$ positive singular values are all $`\asymp t`$, and the signed maximal-cofactor vector $`w`$ has norm $`\asymp Q`$; its coordinate gcd $`g`$ is bounded by a fixed positive integer. The cofactor vector is $`\pm g v`$.

Here is the integer-lattice consequence, including its denominator proof. If $`y\in\mathbb Z^D`$ is a nonzero row vector with $`y\cdot v=0`$, write $`y=\sum_{i=1}^r b_i(R_0)_i`$ by independence. Replacing row $`i`$ in $`R_0`$ by $`y`$ multiplies the signed cofactor vector by $`b_i`$, because every term with a repeated row vanishes under determinant multilinearity. The resulting cofactor vector is integral, so $`b_i w`$ is an integer vector. A fixed integer combination of the coordinates of $`w`$ equals their gcd $`g`$, by Bezout's identity; thus $`g b_i`$ is integral for every $`i`$. Some nonzero $`b_i`$ has absolute value at least $`1/g`$. Using the least positive singular value of $`R_0`$, this gives
```math
                     \|y\|=\|R_0^{\mathsf T}b\|\ \ge\ c_1 t
```
for a uniform $`c_1>0`$. In particular the integer row lattice in the critical kernel hyperplane has no nonzero vector of size $`o(t)`$.

We briefly verify that the invoked normal-form estimates apply here. Input symmetry and integrality imply $`B`$ and $`E`$ are both input-symmetric for large $`Q`$, since their alternating parts satisfy $`Q(B-B^{\rm swap})=-(E-E^{\rm swap})`$. Let $`u`$ be a real unit kernel vector of the first unfolding of $`A`$. The contraction equation gives $`R_B u=O(1/(Qt))`$ and $`B_d u=O(1/Q)`$, where $`B_d`$ denotes diagonal-index rows. Full minors of $`R_B`$ are integral and $`O(1/t)`$ by expanding along $`u`$, so $`\mathrm{rank}R_B\le r`$. Choose $`i`$ with $`|u_i|\ge1/\sqrt D`$ and append $`B(-,e_i,e_i)`$ to $`R_B`$. For any vector $`y`$ in the kernel of the resulting matrix, symmetry and the contraction identities give $`d_i y_i u_i=-E(y,u,e_i)`$, so $`|y_i|=O(\|y\|/t)`$. The distance of $`u`$ from this kernel is therefore bounded below. Projecting $`u`$ orthogonally to that kernel gives a vector of bounded-below norm whose image has size $`O(1/Q)`$. The product of nonzero singular values of the integral matrix is at least 1, while all other singular values are $`O(t)`$. This forces rank $`D`$, since $`Q=t^r`$. Thus $`R_B`$ has rank $`r`$. For any chosen independent $`r`$ rows $`R_0`$, the determinant after adjoining that diagonal row is a nonzero integer. Expanding this determinant along $`u`$ bounds it in magnitude by
```math
               O(\|w\|/Q)+O(1/t),
```
where $`\|w\|`$ is the cofactor norm. Hence $`\|w\|\asymp Q`$ (the upper bound follows directly from the $`O(t)`$ rows). The cofactor norm is the product of the positive singular values, so their upper bounds $`O(t)`$ imply that each is $`\asymp t`$. The coordinate gcd $`g`$ divides the same nonzero bounded integer determinant, so $`g=O(1)`$. This establishes the claimed estimates.

## 2. Purely diagonal errors contradict primitivity

Assume temporarily that $`E_{ijk}=0`$ off the diagonal. Then the off-diagonal-index rows of $`A`$'s first unfolding are exactly $`Q R_B`$, so have rank $`r`$ and their kernel is $`\mathbb R v`$. The whole first unfolding has rank at most $`r`$; its kernel is therefore exactly this line. Thus $`A(v,-,-)=0`$.

Set $`\lambda_j=d_j+E_{jjj}`$, nonzero and bounded away from zero for sufficiently large $`Q`$. Write $`a_j=B(v,e_j,e_j)\in\mathbb Z`$. The diagonal equations say
```math
                         \lambda_j v_j=-Q a_j .
```
All $`a_j`$ are bounded: $`\|v\|=O(Q)`$ and $`\lambda_j=O(1)`$. Equally, if $`a_j\ne0`$, then $`|v_j|\asymp Q`$ uniformly (use the nonzero integer lower bound and $`\lambda_j`$ bounded above). If $`a_j=0`$, then $`v_j=0`$; at least one $`a_j`$ is nonzero since $`v\ne0`$.

If $`P_0 A`$ is integral, $`P_0\lambda_j\in\mathbb Z`$ because the correction $`Q B`$ is integral. Hence on the nonzero support $`v_j`$ divides $`P_0 Q a_j`$. Both $`P_0,Q`$ are powers of two, so the odd part of $`|v_j|`$ divides the bounded nonzero integer $`|a_j|`$. Since $`|v_j|\asymp Q`$, its power-of-two part tends to infinity uniformly on the nonzero support. Thus for all sufficiently large $`Q`$ every coordinate of $`v`$ is even, including the zero coordinates. This contradicts primitivity of $`v`$. This proves assertion 1, regardless of the exponent $`p`$ of the dyadic common denominator.

## 3. The critical-grid argument

Suppose assertion 2 fails. Then for the fixed target, dimension and budgets there is a sequence $`Q\to\infty`$ as in the statement with $`\varepsilon_{\rm off}=o(t^{-1})`$. Enlarge $`P_0`$, if necessary, by an additional power of two until $`P_0\asymp t^2`$; this preserves grid integrality. Let $`L`$ be a fixed positive integer clearing the denominators of the $`d_j`$. Set $`P=L P_0`$, $`K=P E`$, $`z=PQ`$. Then $`K`$ is integral, $`\|K\|=O(t)`$, $`z\asymp t^{r+2}`$. The off-diagonal-index rows $`R_K`$ of its first unfolding have entries $`o(t)`$, because every triple indexed by such a row is off the original diagonal support.

Define the polynomial matrices as in the critical-grid pencil note:
```math
  R(Z)=Z R_B+R_K,\qquad D(Z)=Z B_d+P\mathrm{diag}(d_i)+K_d.
```
Every full $`D`$-minor of $`R(Z)`$ vanishes at $`Z=z`$, since it is then a minor of the first unfolding of $`PA`$. Each has integer coefficients $`O(t^{r+1})=o(z)`$. Reduction modulo the integer $`z`$ forces its constant coefficient to be zero; successively dividing by $`Z`$ repeats the argument. Thus these minors are identically zero. The pencil has rank exactly $`r`$ over $`\mathbb Q(Z)`$ because the leading coefficients of the maximal $`r`$-minors of $`R(Z)`$ include the independent minors of $`R_B`$.

Choose independent $`r`$ rows $`R_0`$ of $`R_B`$ and take the polynomial cofactor vector $`V(Z)`$ of the same rows of $`R(Z)`$. Its leading $`Z^r`$ coefficient is the integer vector $`w`$ of Section 1, nonzero and of norm $`\asymp Q`$. Its coefficient of degree $`j<r`$ has size
```math
                O(t^j \|R_K\|^{\,r-j})=o(t^r)=o(Q).
```
Also $`R(Z)V(Z)=0`$ as a polynomial identity, by the vanished full minors.

The diagonal-index row identity has the form
```math
                     D(Z)V(Z)=(Z-z)G(Z)
```
with a vector $`G\in \mathbb Z[Z]^D`$ of degree at most $`r`$ and uniformly bounded coefficients. Indeed the entries of the left side vanish at $`z`$ since each is the determinant of the chosen $`r`$ rows with an appended diagonal-index row of the first unfolding of $`PA`$. Its coefficients are $`O(tQ+PQ)=O(z)`$. Monic division by $`Z-z`$ gives an integral quotient. Its coefficients are bounded: the constant coefficient of the quotient is minus the constant coefficient of the original polynomial divided by $`z`$, and recursively the next coefficient is the previous quotient coefficient minus the next original coefficient, divided by $`z`$. A bound $`Cz`$ for the original coefficients therefore gives bound $`2C`$ for the quotient for $`z\ge2`$.

Divide the identity by $`z=PQ`$. Coefficientwise, using degree bounded by a fixed constant,
```math
      \mathrm{diag}(d_i)\frac{V(Z)}Q
       +\frac{(Z B_d+K_d)V(Z)}{PQ}
                       =\left(\frac Zz-1\right)G(Z).
```
The second term is coefficientwise $`O(t/P)=O(1/t)`$, and $`Z G(Z)/z`$ tends to zero at least that fast. Hence
```math
             \frac{V(Z)}Q
                   =-\mathrm{diag}(d_i)^{-1}G(Z)+O(1/t)
```
coefficientwise. For degrees $`j<r`$ the left side tends to zero, so the corresponding coefficients of $`G(Z)`$ tend to zero as well. They are integers and must vanish for sufficiently large $`Q`$. Therefore $`G(Z)`$ is divisible by $`Z^r`$.

Since $`D(0)=P\mathrm{diag}(d_i)+K_d`$ is invertible for large $`Q`$ (the error relative to $`P\mathrm{diag}(d_i)`$ is $`O(1/t)`$), the identity $`D(Z)V(Z)=(Z-z)G(Z)`$ forces $`V(Z)`$ to be divisible by $`Z^r`$ also. Explicitly, otherwise let $`j<r`$ be its smallest nonvanishing coefficient degree; coefficient $`j`$ on the left would be $`D(0)V_j\ne0`$, whereas the right side has zero coefficient at that degree. As $`V`$ has degree at most $`r`$ and leading coefficient $`w`$, this means $`V(Z)=Z^r w`$ exactly.

Now $`R(Z)V(Z)=0`$ implies $`R_K w=0`$, and the primitive normal $`v`$ is proportional to $`w`$. All rows of $`R_K`$ are therefore integral lattice vectors orthogonal to $`v`$. They have norm $`o(t)`$, so the lattice lower bound from Section 1 forces every one of them to vanish exactly. By first-input/second-input symmetry of $`E=K/P`$, this also kills any off-support entry indexed in a diagonal-index row: such an entry has indices $`(i,j,j)`$ with $`i\ne j`$, and is equal to $`(j,i,j)`$, lying in an off-diagonal-index row. Thus $`E`$ is purely diagonal for sufficiently large $`Q`$.

This contradicts assertion 1, since $`P_0 A`$ is integral for a dyadic $`P_0`$. Consequently no such sequence with $`\varepsilon_{\rm off} t\to0`$ exists under fixed budgets, which is equivalent to assertion 2 with some positive constant $`c`$ and large enough threshold $`Q_0`$.

## Scope

No explicit uniform numerical value of the constant $`c`$ is claimed; the argument by contradiction and the budget-dependent cofactor constants establish its positivity. Unlike a fixed-order numerical exclusion, both assertions apply for every $`r\ge2`$ and every fixed nonzero rational diagonal coefficient list. They require only the first unfolding rank bound and input symmetry, and hence also hold for complex actual or border CP rank at most $`r`$ whenever $`A`$ is real.

They do not prohibit critical approximations with off-support error of order $`1/t`$. The known $`3q/r+O(1)`$-bit constructions have this order of error; the question of achieving the $`2q/r+O(1)`$ grid with sufficiently large off-support error remains open. No claim of priority, formal verification or peer review is made.
