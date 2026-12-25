# Ideal quarter-grid plateau when each singular strong component has one true null direction

JA20261201 and GPT · 25 December 2026. Independent research, not peer reviewed; no priority or end-to-end formalization claim.

**Theorem.** Let $`A`$ be any square integral matrix, $`C=4I+A`$, and form the strong components of the directed off-diagonal support of $`A`$. Suppose each singular principal block $`C_i`$ on these components has **geometric nullity one**. There is no assumption on its algebraic multiplicity, size, number of finite Smith factors, or generalized-zero primary. There is no restriction on entries *between* components. If $`h`$ is the number of Smith factors of $`C`$ divisible by $`2^{2+q}`$, including the zero factors, then
```math
\|A\|_F^2\ge16h\qquad(q\ge32).
```
Consequently the minimum cost for $`k`$ drops in this class is exactly $`16k`$ in every dimension $`n\ge k`$: a diagonal projection attains it. The theorem is at the **ideal precision 32**, not just 33, and arbitrary triangular coupling is genuinely allowed. It does not prove the unrestricted result if a singular strong component itself has at least two true null directions.

## 1. Why a count of high factors is insufficient

For Smith valuations $`v_i`$ (zeros have valuation infinity), put $`L(C)=\sum_i[\min(v_i,34)-\min(v_i,2)]`$. Each factor with valuation at least 34 contributes 32. For a block upper triangular matrix, the [kernel-count composition lemma](SCC-Primary-Composition.md#1-truncated-2-adic-length-and-composition) gives
```math
L(C)\le\sum_i L(C_i)+2\sum_{i<j}\|A_{ij}\|_F^2.
```
Indeed, the log kernel size mod $`2^t`$ subtracts the log size of an obstruction image relative to the sum for the diagonal blocks. Subtract at 34 and 2; the obstruction at 2 is at most twice the rational rank of the cross-block matrix, hence twice its integral energy. The same reference proves $`L(C_i)\le2\|A_i\|_F^2`$ for nonsingular blocks, including zero singleton perturbations. We will prove that **full length inequality**, not merely the high count, on each doubly unconstrained (nonnormal and possibly defective), singly singular strong block.

## 2. Elementary cofactor and Gram tests

Fix one singular strong block, of dimension $`n`$. Use $`e=\|A\|_F^2, R=e-16`$, $`g=1`$, $`a`$ the algebraic multiplicity of $`-4`$, $`p=e-n+1`$, $`w=e-\mathrm{rank} A`$, $`z=n-\mathrm{rank} A=w+1-p`$. Let $`j`$ count the finite valuations $`v_i>2`$, and let $`S=\sum_{v_i<\infty}\min(32,(v_i-2)_+)`$; thus $`L(C)=32+S`$. Schur gives $`e\ge16`$; the assertion holds at once if $`j=0`$. Henceforth $`j\ge1`$.

The [primitive cofactor](Normalized-Null-Cofactor.md) proof provides a common tree and omitted bases with $`K\ge7`$ for $`g=1,d=4`$, independently of the modulus. The product $`\Delta`$ of the finite positive Smith entries satisfies $`\log_4\Delta\le n-1+\alpha(p-K)`$, $`\alpha=\log_4(5/4)<1/6`$. Indeed, if either primitive null vector has an entry of absolute value at least two the opposite flag contributes 4 excluded edits and the height contributes more than 3; signed-flat vectors on both sides give at least 7. On the lower side $`\nu_2\Delta\ge S+2\max(j,z-1)`$: at least $`j`$ finite factors pay their first two bits, and $`C\equiv A\pmod4`$ also forces at least $`z-1`$ finite factors to be divisible by four (subtract the one true zero). It follows that
```math
e-S/2\ \ge (1-\alpha)p+7\alpha+\max(j,w-p)
\ \ge (1-\alpha)w+\alpha(7+j).                                      \tag{1}
```
The last step uses a convex combination of $`w-p,j`$. By the [local Gram surplus](Local-Gram-Surplus-All-Multiplicity.md), $`w\ge13a+2`$. If $`a\ge2`$, (1) exceeds 16 and proves $`S\le2R`$. In particular *defectiveness has already been covered*, not excluded by hypothesis. We may assume $`a=1`$, whence $`w\ge15`$.

Write $`P`$ for the product of the positive squared singular values of $`A`$. Every row and column is nonempty, including in the singleton singular case. There are at least $`z+1`$ row bases: relative to one basis, every remaining nonzero row can replace one basis member. Likewise there are at least $`z+1`$ column bases. Every such pair gives a nonzero maximal minor by rank factorization. Those minors are all multiples of the product of the nonzero Smith entries of $`A`$. Since $`A\equiv C\pmod4`$, at least $`1+j`$ Smith entries of $`A`$, including zeros, vanish mod four. Cauchy–Binet gives the joint bound
```math
P\ge(z+1)^2 16^{(1+j-z)_+}.                                          \tag{2}
```

## 3. Integer rounding after a retained Gram determinant

Separate the saturated $`-4`$ eigenspace. Because $`a=g=1`$, torsion of $`\mathrm{coker} C`$ injects into the cokernel of the nonsingular quotient (a torsion representative is in the rational image, which intersects the kernel trivially). In the embedded 2-primary torsion use the direct sum $`G`$ of cyclic subgroups with each exponent capped at 34, so $`\log_2|4G|=S`$. Let $`J`$ be the rank on the generalized zero primary of the resulting endomorphism, and $`V,\alpha_2`$ the valuations of the residual even-constant factor product at $`-4,0`$. By the [arbitrary capped-group inequalities](Norm-Aware-Truncated-Torsion.md#1-setup-and-exact-group-inequality),
```math
S\le 2J+V,\qquad \alpha_2\ge(2/32)(S-2J).
```
The [angular transfer](Norm-Orbit-Transfer.md#quarter-grid-reuse-three-exact-circles) at $`q=32`$ then gives $`S/2\le J+B_{\rm spec}`$, where each retained root contributes $`1+\max(.54u,\exp(u)-1-.76u)`$, $`u=\ln^+|\lambda|^2`$. Explicitly, its angular inequality is $`V\le (2+.074)B_{\rm spec}-\theta\alpha_2`$, $`\theta=1.16\ln2`$, with $`.074\le4\theta/32`$; substitute and divide. The exceptional tangent is needed for the excluded root $`-4`$, not for the even residual factor estimate.

In the [five-factor Gram inequality](Five-Factor-Gram-Resultant.md) retain the first logarithm $`.4591\ln P`$ and discard only the nonnegative sums of the *other*, distinct logarithms, which are logarithms of nonzero integer resultants after stripping unit roots. Thus $`w\ge\sum_x F(x)+.4591\ln P`$. Apply the same clipped-log majorant transfer as in the angular paper: $`-4`$ is paid $`F(16)`$; all residual eigenvalues receive at least the residual majorant before adding back the rank; the nil rank contributes $`J`$. Adding rank and dropping the odd residuals yields
```math
 e \ge 1+F(16)+.4591\ln P + S/2 .                                  \tag{3}
```
This is a single use of the Gram determinant. The published scalar certificate gives $`F(16)>13.23645`$ and $`F(16)+.4591\ln16>14.5`$. If $`P\ge16`$, then $`S/2<R+1/2`$, so the **integer** $`S`$ satisfies $`S\le2R`$.

By (2) the only case with $`P<16`$ and $`j\ge1`$ is $`z=2,j=1,9\le P<16`$: for $`z\ge3`$, the first factor is at least 16; for $`z=0,1`$, or $`z=2,j\ge2`$, the second factor is at least 16. Assume $`S\ge2R+1`$. Since $`j=1`$, $`S\le32`$ and $`R\le15`$. Here $`p=w-1`$, so the first part of (1) is $`e-S/2\ge w-\alpha(w-8)`$, which is strictly greater than 15.5 if $`w\ge17`$, contrary to the assumption. Only $`w=15,16`$ remain.

## 4. Excluding the two possible rank surpluses without a matrix search

Put $`r=\mathrm{rank} A-1=R+15-w`$, and write $`r=J+m`$, where $`m`$ counts *all* residual nonzero eigenvalues, with multiplicity. Odd-constant orbits do not change $`V`$; including them in the determinant is harmless. The bound $`S\le2J+V`$ gives $`V\ge2m+2(w-15)+1`$, in particular $`m>0`$.

**If $`w=16`$:** $`r=R-1\le14`$. Removing the positive diagonal entries from the active square leaves a nonnegative absolute-value matrix of spectral radius at least 4: an original $`-4`$-eigenvector gives the coordinate inequality after removing the positive diagonal, and iteration suffices even with zeros in the vector. Nonempty rows remain for every nonsingleton SCC. The [proved row-envelope bound](One-Kernel-Trace-Obstruction.md#1-a-finite-row-envelope-spectral-lemma) then gives $`p\ge12+\sum_{A_{ii}>0}A_{ii}^2`$. (A singular singleton has negative diagonal and the same bound.) Therefore the residual trace is $`T=\mathrm{tr}A+4\le p-8=7`$. Write the residual roots as $`\lambda_i`$. Schur bounds their squared moduli sum by $`R`$, so AM–GM and the lower on $`V`$ imply
```math
 16m\big(2^{6/m}-1\big)\le R+8T\le71 .
```
The left side decreases for positive $`m`$, and it exceeds 71 at $`m=14`$ by the exact integer comparison $`64\cdot224^{14}>295^{14}`$. Contradiction.

**If $`w=15`$:** $`r=R\le15`$. Since $`V>2m`$, at least one residual monic irreducible $`f`$ of degree $`t`$ has $`\nu_2 f(-4)>2t`$; thus $`4\mid f(0)`$. Among the positive squared singular values of $`A`$, the largest is at least 16 and the product of the largest $`t+1`$ is at least 256 (use the exterior spectral radius with the root $`-4`$ and all roots of $`f`$). Let $`x=16^{1/t}`$, let $`H`$ be this top product and $`D`$ its sum. Tangents to the logarithm at 16 and $`x`$, using $`x\le16`$, yield
```math
 D\ge16+tx+x\ln(H/256).
```
If $`t=r`$ then $`D>16+r=e`$, impossible. Otherwise set $`k=r-t>0`$, $`\beta=(r-tx)/k`$. The remaining $`k`$ squared singular values are positive, so $`\beta>0`$, and $`\beta<1<x`$. The log tangent to their product at $`\beta`$ yields $`P\le256\beta^k(H/256)^{1-x/\beta}\le256\beta^k`$. Now put $`u=\ln16, D_0=t(\exp(u/t)-1)\ge u+u^2/(2t)`$. Since $`\beta=1-D_0/k`$,
```math
 k\ln\beta\le -D_0-D_0^2/(2k)
 \le -u-\tfrac{u^2}2(1/t+1/k)
 \le -u-2u^2/r .
```
Thus $`P\le16\exp(-2(\ln16)^2/r)<9`$, since $`r\le15`$, $`2(\ln16)^2/15>1`$, and $`\exp(1)>2`$. This contradicts (2), completing the single-block proof. Section 1 now gives the claimed result under arbitrary inter-component coupling. The proof does not treat a strongly connected singular block with geometric nullity two merely because smaller weak summands worked separately.

[Exact scalar and finite-example replay](evidence/single-null-scc-ideal.py) · [receipt](evidence/single-null-scc-ideal.log). This proof uses the earlier independently checked 318-pattern row-envelope lemma; the new proof steps do not enumerate unknown matrices or assume that bounded numerical experiments prove the result.
