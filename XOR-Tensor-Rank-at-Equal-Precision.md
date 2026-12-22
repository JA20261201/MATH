# Saving one quarter of the rank of XOR tensors under two simultaneous errors

**JA20261201 and GPT** · Independent research note · 21 December 2026 · Version 1.1

## Abstract

Let $`T_n`$ be the addition table tensor of the $`n`$-bit XOR group, of order $`D=2^n`$. We answer the question in Section 5 of [1]. For $`n\ge 2`$ and $`q\ge 7`$ we construct a tensor of complex rank $`3D/4`$ with entries in $`2^{-q}\mathbb Z`$. After subtracting an entrywise integer multiple of $`2^q`$, its relative Frobenius error from $`T_n`$ is $`\eta_q\le 4\cdot 2^{-q/2}`$. A single rank-three decomposition handles all four slices of a two-bit block. Conversely, for $`n\ge 2`$ a relative error of at most $`5/(8D)`$ forces rank strictly greater than $`D/2`$. For two bits the minimum rank is exactly three whenever $`q\ge 8`$ and $`\eta_q\le\varepsilon\le 5/32`$.

## 1. The question and the result

For $`G_n=(\mathbb Z/2\mathbb Z)^n`$, write

```math
T_n(x,y,z)=\mathbf 1_{\{x\oplus y=z\}},\qquad x,y,z\in G_n.
```

Here $`\oplus`$ is bitwise XOR. There are $`D^2`$ ones, so $`\|T_n\|_F=D`$. Write $`R`$ for ordinary tensor rank over $`\mathbb C`$, the least number of outer products of three vectors whose sum is the tensor. The matrix with rows indexed by $`x`$ and columns by $`(y,z)`$ is the first flattening. Its rank is a lower bound on $`R`$.

Let $`q\ge 1`$ be an integer and put $`Q=2^q`$. For $`0\le\varepsilon<1`$, call $`A`$ admissible if

```math
QA\ \text{is integral},\qquad
A=T_n+E+QB,\qquad
B\ \text{is integral},\qquad
\|E\|_F\le\varepsilon D.
```

This is the equal-precision case $`b=q`$ in [1], motivated by the two-error model of [2]. The size of $`B`$ is unrestricted. The condition on $`QA`$ applies to the entries of the final tensor. Write $`m(n,q,\varepsilon)`$ for the minimum admissible rank.

**Theorem 1.** Put $`t=2^{\lfloor q/2\rfloor}`$ and $`e=q\bmod 2`$, so $`Q=2^e t^2`$. Define

```math
\eta_q=\frac{1}{4t^2}
\begin{cases}
\sqrt{94t^2+304} & e=0,\\
\sqrt{74t^2+42} & e=1.
\end{cases}
```

1. For every $`n\ge 2`$ and $`q\ge 7`$ there is an admissible tensor of rank exactly $`3D/4`$ with relative error $`\eta_q\le 4/\sqrt Q`$.
2. For $`n\ge 2`$ and $`q\ge 1`$, if $`\varepsilon\le 5/(8D)`$ then $`m(n,q,\varepsilon)>D/2`$. For $`n=1`$ the same conclusion holds when $`q\ge 1`$ and $`\varepsilon\le 1/6`$.
3. For $`q\ge 8`$ and $`\eta_q\le\varepsilon\le 5/32`$ we have $`m(2,q,\varepsilon)=3`$.

Thus the answer to the existence question in [1] is **yes**, with $`c=1/4`$. One may take any $`q_n\to\infty`$ and the budgets $`\varepsilon_n=\eta_{q_n}`$ for all sufficiently large $`n`$. The error budget matters. If $`\varepsilon=0`$, an identity slice modulo $`Q`$ forces rank at least $`D`$.

| $`q`$ | Relative error $`\eta_q`$ | Rank of the constructed two-bit tensor |
|---:|---:|---:|
| 7 | 0.27001203 | 3 |
| 8 | 0.15244388 | 3 |
| 9 | 0.13456025 | 3 |
| 10 | 0.07586451 | 3 |
| 20 | 0.00236703 | 3 |
| 32 | 0.00003698 | 3 |

## 2. A two-bit construction

**Design.** We seek a polynomial tensor $`U(t)`$ of rank three at the evaluation point. In $`U(t)/t^2`$, the coefficients of degrees zero and one make a small real error. The coefficient of degree two must be the entire XOR tensor. A cubic term would leave a multiple of $`t`$, too small a power to guarantee divisibility by $`Q`$. We make it vanish. The remaining terms must pass an integer divisibility test.

The ordinary Walsh expansion of $`T_2`$ has four terms. We fit three of the four characters into the quadratic coefficient of a tensor on two columns per mode. A separate outer product supplies the fourth character. The degree-four corrections below enforce the required divisibility while leaving the target coefficient unchanged.

### 2.1. Explicit factors

Order the entries of each vector by $`00,01,10,11`$. All vectors below are columns. Define

```math
\begin{aligned}
P&=(0,1,0,1)^\top, & Z&=(0,-1,2,1)^\top,\\
V&=(3,1,1,-1)^\top/2, & h&=(1,1,-1,-1)^\top,\\
w&=(1,-1,-1,1)^\top, & f&=t-et^3.
\end{aligned}
```

Choose $`a,b,c,p,r`$ by parity. For **even** $`q`$ use

```math
\begin{aligned}
a&=(1,2,-1,0)^\top,\\
b&=(1,0,1,0)^\top/4,\\
c&=(-1,2,1,0)^\top/16,\\
p&=(4,1,4,1)^\top+tw+t^4(1,0,1,0)^\top/2,\\
r&=w+t^4(1,14,-1,16)^\top/8 .
\end{aligned}
```

For **odd** $`q`$ use

```math
\begin{aligned}
a&=(-2,2,3,-1)^\top,\\
b&=(1,1,0,0)^\top,\\
c&=(1,0,1,0)^\top,\\
p&=w+t^2(0,4,0,0)^\top,\\
r&=w+t^2(-3,1,3,-1)^\top .
\end{aligned}
```

Set

```math
\begin{aligned}
X_0&=P-fh+t^4a, & X_1&=Z-t^2h+t^4b,\\
Y_0&=P+fh/2,    & Y_1&=V+t^2h/2+t^4c,\\
(g_0,g_1,g_2,g_3)&=\big(-2t,1+t^2,(e-1)t,t^2-e\big).
\end{aligned}
```

The whole construction is the following single tensor, evaluated at the value of $`t`$ in Theorem 1.

```math
\begin{aligned}
U(t)&=\frac12\sum_{i,j,k\in\{0,1\}}g_{i+j+k}\,
       X_i\otimes X_j\otimes Y_k
       +\frac{t^{2e}}4\,p\otimes p\otimes r,\\
A_{2,q}&=t^{-2}U(t).
\end{aligned}
```

### 2.2. Why the rank is three

The two slices of the $`2\times2\times2`$ core $`C_{ijk}=g_{i+j+k}`$ are

```math
M_0=\begin{pmatrix}g_0&g_1\\g_1&g_2\end{pmatrix},\qquad
M_1=\begin{pmatrix}g_1&g_2\\g_2&g_3\end{pmatrix}.
```

They are linearly independent since

```math
\det M_0=-1-2et^2-t^4<0,\qquad \det M_1=t^4-e>0.
```

Indeed, real proportional matrices of size two cannot have determinants of opposite signs. The polynomial $`\det(M_0+uM_1)`$ has negative constant term and positive quadratic coefficient. Its two distinct real roots give two nonzero rank-one matrices spanning the slice space. Expressing both slices in this basis gives two outer products for the core. The third outer product is explicit in $`U`$. This proves $`R(A_{2,q})\le3`$ over both $`\mathbb R`$ and $`\mathbb C`$.

For equality, let $`[v_1,v_2,v_3]_{012}`$ denote the determinant of the first three rows of the displayed columns. Direct substitution gives

```math
\begin{aligned}
{}[X_0,X_1,p]_{012}&\equiv
\begin{cases}
8\pmod {16}&e=0,\\
2\pmod 8&e=1,
\end{cases}\\
{}[2Y_0,2Y_1,r]_{012}&\equiv8\pmod {16}.
\end{aligned}
```

For the first line, substitution at zero suffices modulo $`16`$ for even $`q`$ and modulo $`8`$ for odd $`q`$. In the second line the constant determinant is $`8`$. The last two columns are unchanged modulo $`16`$ and agree with one another modulo $`2`$. Hence even a change by $`8`$ times an integer vector in the first column leaves the determinant unchanged modulo $`16`$.

The two column maps are injective. Before applying them the tensor consists of the two-dimensional core together with a nonzero scalar in a separate third coordinate in every mode. The core has first flattening rank two because $`M_0`$ is invertible. The extra coordinate raises that matrix rank to three. The injective maps preserve it because they admit left inverses. This proves equality without any tensor-rank additivity assumption.

### 2.3. The two errors

Write $`U(t)=\sum_{j=0}^{14}U_jt^j`$. For a nonzero dyadic rational $`x`$ let $`\nu_2(x)`$ be the unique integer $`v`$ such that $`x=2^v m`$ with $`m`$ odd. Put $`\nu_2(0)=+\infty`$ and take the minimum over entries for a tensor.

Expansion of the factors gives the following short certificate. A dash denotes the zero tensor.

| Degree $`j`$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $`\nu_2(U_j)`$, even | 0 | −1 | 0 | — | 0 | −4 | −5 | — | −6 | −7 | −6 | — | −7 | −6 | −9 |
| $`\nu_2(U_j)`$, odd | −1 | −2 | 0 | — | 1 | −2 | −1 | 0 | −1 | −2 | −2 | 0 | −2 | −2 | −1 |

The remaining identities are

```math
\begin{gathered}
U_2=T_2,\qquad U_3=0,\qquad \langle U_0,U_1\rangle_F=0,\\
\left(\|U_0\|_F^2,\|U_1\|_F^2\right)=
\begin{cases}(304,94)&e=0,\\(42,74)&e=1.\end{cases}
\end{gathered}
```

One way to check the target coefficient is to put $`\mathbf j=(1,1,1,1)^\top`$ and $`v=(1,-1,1,-1)^\top`$. In either parity the quadratic coefficient from the core is

```math
\frac14\left(\mathbf j^{\otimes3}+v^{\otimes3}+h^{\otimes3}\right).
```

The last outer product contributes $`w^{\otimes3}/4`$. The sum is the Walsh expansion of $`T_2`$.

For reproducibility, all entries of the certificate can also be computed using integers. Replace $`X,Y,p,r`$ by $`\widehat X=4X,\widehat Y=16Y,\widehat p=2p,\widehat r=8r`$. For each of the 64 triples $`(x,y,z)`$ expand

```math
\begin{aligned}
512U_{xyz}(t)
={}&\sum_{i,j,k=0}^1 g_{i+j+k}\,
\widehat X_i(x)\widehat X_j(y)\widehat Y_k(z)\\
&+4t^{2e}\widehat p(x)\widehat p(y)\widehat r(z).
\end{aligned}
```

Take coefficients using $`[t^j](FG)=\sum_{a=0}^j [t^a]F\,[t^{j-a}]G`$, and divide by $`512`$. This finite expansion is implemented in the companion verifier.

Now put

```math
E=\frac{U_0+tU_1}{t^2},\qquad
B=\frac1{2^e}\sum_{j=4}^{14}t^{j-4}U_j .
```

The table gives $`2^e(U_0+tU_1)`$ integral. For even $`q\ge8`$, $`16`$ divides $`t`$, and every $`j\ge4`$ satisfies $`\nu_2(U_j)+4(j-4)\ge0`$. For odd $`q\ge7`$, $`8`$ divides $`t`$, and $`\nu_2(U_j)+3(j-4)\ge1`$. Thus $`B`$ is integral in both cases. Consequently

```math
A_{2,q}=T_2+E+QB,\qquad QA_{2,q}\ \text{is integral}.
```

The squared norms and orthogonality above give $`\|E\|_F/4=\eta_q`$. Substituting $`t\ge16`$ for even $`q`$ and $`t\ge8`$ for odd $`q`$ gives $`\eta_q\le4/\sqrt Q<1`$.

## 3. From two bits to any number of bits

For $`m\ge0`$ let $`\chi_s(x)=(-1)^{s\cdot x}`$ for $`s,x\in G_m`$, with the dot product taken modulo two. Character orthogonality gives

```math
T_m=2^{-m}\sum_{s\in G_m}\chi_s^{\otimes3}.
```

The first flattening contains an identity matrix. Hence both its matrix rank and the tensor rank are $`2^m`$, including $`T_0=(1)`$.

Group corresponding modes in the product

```math
A_{n,q}=A_{2,q}\otimes T_{n-2}.
```

The target, error and integer correction are respectively $`T_n`$, $`E\otimes T_{n-2}`$ and $`B\otimes T_{n-2}`$. Integrality is preserved because the second factor has integer entries. The relative error is unchanged by multiplicativity of the Frobenius norm. The displayed decompositions give a rank upper bound of $`3\cdot2^{n-2}`$. The first flattening is a Kronecker product of matrices of ranks $`3`$ and $`2^{n-2}`$ up to an ordering of indices. This gives the matching lower bound for the constructed tensor. $`\square`$

## 4. A lower bound from all maximal minors

We prove Theorem 1(2). Suppose $`R(A)\le D/2`$ and set $`S=A-QB=T_n+E`$. Write $`\tau=\|E\|_F\le\varepsilon D`$. Thus $`\tau\le 5/8`$ for $`D\ge 4`$ and $`\tau\le 1/3`$ for $`D=2`$. Apply the following argument to each of the first two flattenings, both of size $`D\times D^2`$.

**Integrality.** Every maximal minor of either flattening of $`S`$ is an integer. In the column expansion, a term using $`j>D/2`$ columns from $`A`$ vanishes. Each surviving term is a multiple of $`Q^{D-2j}`$ by factoring out $`1/Q`$ from each column of $`A`$ and $`Q`$ from each column of $`-QB`$. The exponent is nonnegative.

**A basis with integer coordinates.** Each standard basis vector $`e_i`$ occurs $`D`$ times in the target. Among the corresponding columns of $`S`$ choose $`u_i`$ minimizing $`\|u_i-e_i\|_2`$. Put $`M=[u_1,\ldots,u_D]`$ and $`\rho=\|M-I\|_F`$. Then $`D\rho^2\le\tau^2`$, so $`\sum_i\|u_i-e_i\|_2\le\sqrt D\,\rho\le\tau`$. By multilinearity and Hadamard's inequality,

```math
|\det M-1|\le\prod_i(1+\|u_i-e_i\|_2)-1
\le \exp(5/8)-1<1.
```

Hence $`\det M=1`$. Replacing one column of $`M`$ by any column of $`S`$ gives an integer determinant, so Cramer's rule gives integer coordinates in this basis for every column of $`S`$.

**Equal columns.** Suppose a column $`v`$ with target $`e_i`$ differs from $`u_i`$. Write $`r=\|v-e_i\|_2`$. Removing $`v`$ leaves at least $`D-1`$ columns in every class, each with error at least that of its representative. Thus $`r^2+(D-1)\rho^2\le\tau^2`$. Now $`v-u_i=Mk`$ for some nonzero $`k\in\mathbb Z^D`$. Since $`\|M-I\|_{\mathrm{op}}\le\rho<1`$,

```math
1-\rho\le(1-\rho)\|k\|_2\le\|Mk\|_2=\|v-u_i\|_2\le r+\rho.
```

Thus $`r+2\rho\ge 1`$. Applying Cauchy–Schwarz to $`(r,\sqrt{D-1}\,\rho)`$ and $`(1,2/\sqrt{D-1})`$ gives

```math
1\le(r+2\rho)^2\le
\left(1+\frac{4}{D-1}\right)\tau^2
\le\begin{cases}
175/192 & D\ge 4,\\
5/9 & D=2.
\end{cases}
```

Both bounds are below one. Thus columns equal in the target remain equal in $`S`$.

**XOR symmetry.** The first flattening now shows that $`S(x,y,z)`$ depends only on $`(x,y\oplus z)`$. The second shows dependence only on $`(y,x\oplus z)`$. In particular,

```math
S(x,y,z)=S(x,0,y\oplus z)=S(0,0,x\oplus y\oplus z).
```

Write the last expression as $`c(x\oplus y\oplus z)`$. Each argument of $`c`$ occurs $`D^2`$ times, so $`\|c-\delta_0\|_2\le\varepsilon`$. The slice $`S(x,y,0)=c(x\oplus y)`$ has determinant one because its columns are the selected representatives in order.

**Dyadic units.** The Walsh eigenvalues $`\lambda_s=\sum_{u\in G_n}c(u)\chi_s(u)`$ are dyadic rationals with product one. Each is a signed power of two, since any odd prime in a reduced numerator would survive in the product. Cauchy–Schwarz gives

```math
|\lambda_s-1|\le\sqrt D\,\varepsilon
\le\frac{5}{8\sqrt D}<\frac12 .
```

Thus every eigenvalue is one. It follows that $`c=\delta_0`$ and $`S=T_n`$. Now $`A=T_n+QB`$ is integral. Its slice at $`z=0`$ reduces to the identity modulo two, so its determinant is odd. This gives $`R(A)\ge D`$, a contradiction. $`\square`$

**Two bits.** For $`D=4`$ the lower bound is three up to $`\varepsilon=5/32`$. The formula for $`\eta_q`$ decreases within each parity and gives $`\eta_9^2=9493/524288<\eta_8^2=1523/65536<(5/32)^2`$. The construction therefore attains the lower bound for every $`q\ge 8`$ and $`\eta_q\le\varepsilon\le 5/32`$, proving Theorem 1(3).

## 5. Scope and verification

### What the divisible error can hide

At $`q=10`$ we have $`t=32`$ and $`Q=1024`$. At the single position $`(00,00,00)`$ the even construction gives

```math
A_{2,10}(00,00,00)
=1+\frac{17}{256}-1024\cdot36\,549\,806\,816\,287.
```

The first term is the target. The second is the small real residual at this position, obtained from $`(4+2t)/t^2`$. The last is an allowed integer multiple of $`1024`$. The magnitude of the raw entry explains why the saving in rank has no immediate interpretation as a reduction in machine storage or runtime.

### The revised bound and its limits

Section 4 now estimates a single determinant in each flattening and uses integer coordinates to compare columns. This extends the two-bit interval from $`[\eta_q,1/12]`$ for $`q\ge 10`$ to $`[\eta_q,5/32]`$ for $`q\ge 8`$. The construction is unchanged. At $`q=7`$ it gives rank three with $`\eta_7>5/32`$, so these bounds leave the minimum at that budget open.

The lower bound in Section 4 applies to smaller errors as the dimension grows. It does not prove that $`3D/4`$ is optimal for general $`D`$. The construction permits large entries in $`QB`$. It gives no compression guarantee for ordinary norm approximation alone. It also makes no claim about Strassen's asymptotic rank conjecture or the matrix multiplication exponent.

**Further question.** For some fixed $`n\ge3`$, can one attain rank strictly below $`3\cdot2^{n-2}`$ as $`q\to\infty`$ with vanishing relative error and $`b=q`$? A single such block would improve the fraction for all larger $`n`$ by Section 3.

### Reproducing the computation

Run [verify_xor_rank.py](verify_xor_rank.py) with Python 3.9 or later. It uses only the standard library.

```bash
python3 verify_xor_rank.py
```

The verifier checks polynomial coefficients, the signs of the constant and leading terms of the matrix pencil, the two determinant congruences and the numerical inequalities in Section 4. A second implementation checks 62 precisions with exact fractions, including $`q=7,8,9`$. Decimal values are used only for display. The proof of the general lower bound is in Section 4. The script checks its constants only.

**Contributions and status.** JA20261201 proposed pursuing applications of arithmetic tensor geometry and initiated the follow-up. ChatGPT developed the construction and proofs, wrote the verifier and drafted this note. Feedback from Gemini prompted the reexamination of the error budget in Section 4. This working draft has not been peer reviewed. No priority claim is made.

## References

1. [*Rank stability of Latin square tensors under two simultaneous errors*](https://github.com/JA20261201/MATH/blob/5f208c7fc75a1a926657f7ffc7f2cb6c28d6906a/README.md#5-scope-and-open-question), version 1.0, 21 December 2026, Section 5. Earlier research note in this project.
2. OpenAI, [*Arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), 11 December 2026 edition. Theorem 2.1 gives the underlying single-cut minor argument, and the discussion following its high-precision lower bound gives a matrix example. Section 4 above uses integrality of a family of maximal minors and XOR symmetry.
