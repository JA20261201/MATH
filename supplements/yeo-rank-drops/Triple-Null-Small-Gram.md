# A determinant gap at triple nullity and surplus 42

JA20261201 and GPT · Written proof and reproducible rational constant checks. Not peer reviewed or end-to-end formally verified.

**Lemma.** Suppose an integral matrix has at least three squared singular values at least 16, and its squared Frobenius energy minus its rank is 42. Then the product $`P`$ of its positive squared singular values is strictly less than 100. Neither nilpotent chain lengths nor a choice of precision enters this assertion. Three high modes exist, in particular, if $`\dim\ker(A+4I)=3`$, by min–max.

**Proof.** Write $`\mu`$ for the positive Gram roots. From the [five-factor auxiliary](Five-Factor-Gram-Resultant.md), retaining the determinant resultant,
```math
42\ \ge\sum_{\mu>0}F(\mu)+0.4591\log P.
```
Here unit roots have $`F(1)=0`$. All other auxiliary resultants on the nonzero, nonunit roots are nonzero integers. Suppose $`P\ge100`$. After charging three copies of $`F(16)`$ the budget is strictly less than $`0.177`$. On $`x>1`$, the five-factor auxiliary is strictly convex, since the logarithmic factors have only real roots at or below 1. Its minimum there is strictly greater than 0.08 (stationary point between 1.069567 and 1.069568), and $`F(1.5)>0.23`$. It is increasing beyond 1.5. Also $`F'(16)>0.9`$; since all other costs are nonnegative, the top-three surplus $`\Delta=\sum_{i=1}^3(\mu_i-16)`$ satisfies $`0\le\Delta<0.2`$.

Of the remaining roots, let $`k`$ exceed one, with total excess $`s=\sum(\mu-1)`$ on those roots. Since each uses over 0.08 of the budget, $`0\le k\le2`$. Every such root is less than 1.5, so $`s\le k/2`$. Let $`M`$ count residual roots below one. Their total deficit is exactly $`D=3+\Delta+s`$, since total surplus over all positive roots is 42. In particular $`M>D`$.

The proof depends on a second, independent use of integrality, not adding another budget term. Evaluating the integral monic Gram polynomial stripped of zeros and unit roots at 1 gives $`\prod_{\mu\ne1,\mu>0}|\mu-1|\ge1`$. For $`M\ge9`$, AM–GM on the negative and top roots and the positive-root bound would give
```math
1\le (15+1/15)^3 2^{-k}\left(\frac{16/5+k/2}{9}\right)^9 < 1
```
for each $`k=0,1,2`$. Here $`(D/M)^M`$ decreases for $`M>D`$; the three rational right sides are less than 0.311, 0.574 and 0.898 respectively. Thus $`M\le8`$.

Bound the top product by $`(16+1/15)^3`$, the residual positive product by $`e^s`$, and the subunit product by $`(1-(3+s)/M)^M`$ using AM–GM. The product of the last two bounds decreases with $`s\ge0`$, since its logarithmic derivative is $`1-[1-(3+s)/M]^{-1}<0`$. At $`s=0`$ it increases with $`M>3`$ since $`\log(1-u)+u/(1-u)>0`$ for $`0<u<1`$. Therefore
```math
P\le (16+1/15)^3(5/8)^8<97,
```
contradicting $`P\ge100`$. The conclusion is $`P<100`$; the conditional 97 bound is not asserted unconditionally.

[Exact integer/rational checks](evidence/triple-null-small-gram.py) · [receipt](evidence/triple-null-small-gram.log). The script certifies the elementary constants and the three resultant comparisons, not the abstract Gram or matrix arguments.
