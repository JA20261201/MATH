# An effective precision threshold for the S₃ two-error rank

> [后续证明](S3-Precision-Threshold-16.md)沿用本文的核提升论证，改进子式估计并补充模运算核验，将充分门槛从 60 降至 16。

**Addendum to [The eventual matched two-error rank of the multiplication tensor of S₃](https://github.com/JA20261201/MATH/blob/9ed292b5c7a7dca7f604b596dcfda775fb81a369/S3-Matched-Two-Error-Rank.md).**  
Computer-assisted mathematics; not independently peer reviewed.

**结论：对每一个整数 $`q\ge 60`$，最少恰好需要 6 个乘积项。** 这是一个明确的充分门槛，不表示 60 是最小门槛。此证明继续使用原论文的有限整数枚举，新增部分只负责把原来的两个极限步骤替换成可计算的不等式；不是 Lean 认证。

## 1. Claim and plan

Use the notation and rank model of the linked manuscript. For emphasis, $`Q=2^q`$, $`A=T+QB+E`$, $`QA`$ and $`B`$ are integral, and $`\|E\|_F\le6/Q`$. Tensor rank means complex CP rank. Put $`X=QA`$ and $`D=QE`$, so $`D`$ is integral,

```math
\|D\|_F^2\le36,\qquad X=D+QT+Q^2B.
```

The uniform upper bound of six holds by the previously displayed six-term construction, independently of this addendum. Suppose for contradiction that $`q\ge60`$ and $`\mathrm{rank}_{\mathrm{CP}}(X)\le5`$. Replace the original group tensor $`1[gh=k]`$ by $`1[ijk=e]`$ by permuting its third index, as in the published proof.

The earlier exclusion uses the Frobenius budget and three kinds of conditions on $`D`$: unfolding ranks at most five; nonzero exact first-order kernel/lift pairs in all three modes; and vanishing of all $`11\times11`$ minors of specified Koszul matrices. The published proof obtains these from an unbounded sequence. The next two sections prove the needed conditions for the single proposed $`q`$.

## 2. Exact kernel/lift pairs from one large finite precision

In any of the three modes use the $`36\times6`$ matrix unfolding $`F`$ of $`D`$, $`M`$ of $`T`$, and $`N`$ of $`B`$. First, every sixth-order minor of $`F`$ is divisible by $`Q`$, since the corresponding minor of $`F+QM+Q^2N`$ vanishes. For any sixth-order square submatrix $`V`$ of $`F`$, if $`\sigma_1,\ldots,\sigma_6`$ are its singular values, then

```math
|\det V|=\prod_i\sigma_i\le
 \left(\frac{\sum_i\sigma_i^2}{6}\right)^3\le 6^3=216<2^8 .
```

This is enough to conclude $`\mathrm{rank}F\le5`$ once $`q\ge8`$.

Since complex rank at most five implies all unfolding ranks of the integral $`X`$ at most five, the 2-adic kernel of its given unfolding contains a primitive vector $`x\in\mathbf Z_2^6`$ (at least one odd coordinate). It satisfies

```math
Fx+QMx+Q^2Nx=0 .
```

Let $`e`$ be the largest exponent of 2 in a nonzero invariant factor of $`F`$ over $`\mathbf Z_2`$, or $`0`$ if $`F=0`$. The vector $`-Fx/Q`$ is integral and lies in the $`\mathbf Q_2`$-column span of $`F`$. Applying Smith normal form to $`F`$ gives $`y\in 2^{-e}\mathbf Z_2^6`$ with $`Fy=-Fx/Q`$. This use of $`2^{-e}`$ is just a bookkeeping scale; we do not need a bound for $`e`$. Define the integral $`72\times12`$ matrix

```math
L=\begin{pmatrix}F&0\\M&-F\end{pmatrix}.
```

Then with $`w=2^e(x,y)\in\mathbf Z_2^{12}`$,

```math
Lw=2^e(Fx,Mx+Fx/Q)\in2^{q+e}\mathbf Z_2^{72}.
```

Write $`f`$ for the largest exponent in a nonzero invariant factor of $`L`$; take $`f=0`$ if its rank is zero. If $`s=\mathrm{rank}L\ge1`$, each nonzero $`s\times s`$ minor is bounded in size by

```math
(108/s)^{s/2}\le (108/12)^6=531441<2^{20}.
```

Indeed $`\|L\|_F^2=2\|F\|_F^2+\|M\|_F^2\le108`$; the bound follows by the same singular-value argument, and $`(108/t)^{t/2}`$ is increasing for $`1\le t\le12`$. In Smith normal form the sum of the nonzero invariant exponents is the minimum 2-adic valuation of the nonzero maximal minors. Thus $`f\le19`$. In Smith coordinates for $`L`$, every component of $`w`$ corresponding to a nonzero invariant factor is divisible by $`2^{q+e-f}`$. Setting those components to zero gives an exact kernel vector $`w'`$ with $`w'-w\in2^{q+e-f}\mathbf Z_2^{12}`$, as integral invertible changes of basis preserve divisibility. After division by $`2^e`$, call its components $`x',y'`$. The difference $`x'-x`$ is even for $`q\ge20`$, so $`x'\ne0`$, and

```math
F x'=0,\qquad M x'=F y'.
```

This works separately in all three modes, with no relation of their chosen Smith bases assumed.

In tensor notation choose the resulting triples $`D_x=D_y=D_z=0`$ and $`D_\alpha=T_x,D_\beta=T_y,D_\gamma=T_z`$, using the appropriate mode for each contraction. For instance $`T(x,y,\cdot)=D(\alpha,y,\cdot)=0`$, because $`y`$ annihilates the second mode of $`D`$, and

```math
T(x,\beta,\cdot)=D(\alpha,\beta,\cdot)=T(\alpha,y,\cdot).
```

Their cyclic companions give all pairwise zero-product and lift-compatibility equations in the original proof. The augmented unfolding rank constraints follow immediately from $`\mathrm{rank}F\le5`$ and $`Mx'=Fy'`$. Kernel vectors may be over $`\mathbf Q_2`$; in the rational normalized cases the target equations have rational solutions by Gaussian elimination. In the final modular test, each lift can be chosen with denominators prime to 151: a nonzero $`j\times j`$ minor of an unfolding has absolute value at most $`(36/j)^{j/2}<151`$ for $`1\le j\le5`$, so some maximal independent minor is invertible modulo 151. The particular gauges in the proof require at most additional division by 2, which is allowed modulo 151. No CP factorization is performed modulo any prime.

## 3. The finite-precision Koszul tests

For each fixed choice of three slice combinations, let $`P`$ be the integer coefficient matrix and $`K(U)`$ the block skew matrix

```math
K(U)=
\begin{pmatrix}0&C&-B_0\\-C&0&A_0\\B_0&-A_0&0\end{pmatrix}
```

where $`A_0,B_0,C`$ are the three slice combinations for $`U`$. A decomposable CP term contributes rank at most two, so $`K(X)`$ has rank at most ten. Restriction to a subset of coordinates, a permutation of a mode or basis, or the signed permutations used to normalize kernels does not alter this bound; in all cases it also preserves the congruence $`K(D)\equiv K(X)\pmod Q`$. Hence every integer $`11\times11`$ minor of $`K(D)`$ is divisible by $`Q`$.

The fixed coefficient arrays in the certificates, allowing even the alternate array, are

```math
P_1=\begin{pmatrix}
 1&2&3&-1&1&4\\ -3&1&2&2&-1&3\\1&-2&3&0&1&-1
 \end{pmatrix},
 \quad
 P_2=\begin{pmatrix}
 1&2&-1&3&-2\\ 3&-2&4&1&2\\2&1&3&-1&5
 \end{pmatrix},
 \quad
 P_3=\begin{pmatrix}
 2&-3&4&5&8\\ -7&-2&9&4&3\\3&8&-5&1&7
 \end{pmatrix}.
```

The maximum absolute row sums of $`P_iP_i^{\mathsf T}`$ are $`49,77,288`$ respectively. Each slice occurs twice in the block skew matrix, so $`\|K(D)\|_F^2\le 2\cdot288\cdot36=20736`$, including after restricting to the smaller tensor. For an eleventh-order minor the singular-value bound is therefore

```math
|\det V|\le(20736/11)^{11/2}<2^{60}.
```

For example the last inequality is the integer inequality $`20736^{11}<2^{120}11^{11}`$ after squaring. A multiple of $`Q\ge2^{60}`$ in this range must be zero. Thus $`K(D)`$ has rank at most ten over $`\mathbf Q`$, and an integer Koszul minor nonzero modulo 101 is a valid contradiction just as in the original exhaustive certificate. This argument does not claim that the entire residual $`D`$ has complex border rank at most five at finite $`q`$; that much is not required.

## 4. Applying the verified finite branches

With the same integral budget, §2 supplies exactly the three cyclic kernel and lift premises used for the support classification and localized augmented-rank tests in the linked proof. §3 supplies all its fixed Koszul tests. Consequently its finite certificate excludes $`D`$ without taking a subsequence. It includes the final enumeration of 915,456 candidates, each with an eleventh-order minor nonzero modulo 101. The contradiction proves $`m(q)\ge6`$ for each $`q\ge60`$; the uniform construction proves equality.

Remark: the conservative $`60`$ covers the alternate coefficient array included in the reproduction sources, not just those used in the final execution. This conclusion gives no value for an optimum at any smaller $`q`$, and no claim that $`60`$ is the least sufficient threshold. No new finite search is needed.

