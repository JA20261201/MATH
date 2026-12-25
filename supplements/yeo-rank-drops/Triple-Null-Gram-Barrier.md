# A four-factor Gram barrier excludes the last surplus-42 profiles

JA20261201 and GPT. Written proof with an exact rational certificate. Not peer reviewed; no priority claim.

**Claim.** Let $`A`$ be an integral matrix and let $`P`$ be the product of the positive eigenvalues of $`A^TA`$. If at least three of these eigenvalues are at least $`16`$ and $`P\ge100`$, then $`\|A\|_F^2-\mathrm{rank} A\ge43`$. The matrix need not be normal. For example, a three-dimensional true kernel of $`4I+A`$ ensures the three-eigenvalue condition by min--max. This elementary auxiliary lemma concerns the total Gram product, not the position of a particular eigenvector.

For $`x>0`$, away from the roots of the factors, use
```math
f(x)=x-1-\frac{116\ln x+6\ln|x-1|+7\ln|2x-1|+3\ln|3x-2|}{200},
\qquad f(1):=0 .
```
On each of $`(0,1/2),(1/2,2/3),(2/3,1),(1,\infty)`$ the second derivative is strictly positive: each negative log term has second derivative equal to its positive coefficient divided by the squared distance from its root. The derivative has opposite signs at the endpoints of four rational brackets with endpoints in units of $`1/10000`$: $`[3991,3992]`$, $`[6019,6020]`$, $`[7439,7440]`$, $`[10816,10817]`$. Each bracket therefore encloses the minimum on its own interval. Throughout every bracket $`f(x)>3/1000`$. In fact its lower bounds rounded down to six decimals are $`0.006302,0.004092,0.003305,0.102606`$. Thus $`f`$ is nonnegative on every relevant positive Gram root, and is increasing from $`16`$ onward. The root $`1`$ is removed before taking resultants. Neither $`1/2`$ nor $`2/3`$ is a root because rational eigenvalues of monic integer polynomials are integers.

Let $`w=\|A\|_F^2-\mathrm{rank}A`$ and let $`Q(X)`$ denote the monic integral Gram characteristic polynomial after removing zero and unit roots with multiplicity. For each $`h=X-1,2X-1,3X-2`$ the product of $`h(y)`$ over the roots of $`Q`$ is a nonzero integer (its resultant with $`Q`$), and its logarithmic absolute value is nonnegative. Keeping the determinant term, rather than discarding it with the other log products, yields
```math
w\ge \frac{29}{50}\ln P+\sum_{y>0} f(y)\ge\frac{29}{50}\ln P+3 f(16).
```
At $`P=100`$ the final lower bound is strictly greater than $`42.0701`$, hence the integral $`w`$ is at least $`43`$. All constants are certified with exact rational arithmetic: for $`1\le u\le2`$, sum $`2\sum_{i=0}^{17}t^{2i+1}/(2i+1)`$ with $`t=(u-1)/(u+1)`$; the omitted tail is between zero and $`2t^{37}/[37(1-t^2)]`$. Binary rescaling handles all positive log arguments, with outward rounding for negative binary exponents. On a stationary bracket use its left endpoint for $`x-1`$ and each linear factor's larger absolute endpoint for the upper logarithm.

**Use in the triple-null exhaustion.** The survivors at $`w=42`$ of the separate exact joint filter have $`(j,c,L)=(2,4,1)`$ or $`(3,5,1)`$. The glue--Gram inequality $`P\ge(c+1)^2 4^L`$ gives $`P\ge100`$ in either case (respectively $`100`$ and $`144`$); the claim is incompatible with $`w=42`$. This does not rely on the cyclic factors having equal lengths, the existence of a matching exact Gram root, or any unproved matrix-realizability assumption.

[Exact certificate](evidence/triple-null-gram-four-factors.py) · [receipt](evidence/triple-null-gram-four-factors.log). This is written mathematics and executable scalar verification, not an end-to-end proof-assistant formalization.

The same inequality is independently certified without a logarithm library using [rational exponential Taylor bounds](evidence/triple-gram-independent.py) ([receipt](evidence/triple-gram-independent.log)).
