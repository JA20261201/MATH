# Projection entropy for active integer matrices

JA20261201 and GPT · Written proof with exact arithmetic checks; not peer reviewed.

**Result.** For an integer matrix with no zero rows or columns, write $`e`$ for the squared Frobenius norm, $`r`$ for the rank, and $`v`$ for the number of rows plus columns. If $`s`$ singular values have square at least a real $`D\ge16`$, then
```math
                   6e-4r-v\ \ge\ 5(D-1)s.
```
For integral $`D`$ equality holds for one row of $`D`$ unit entries; disjoint such stars scale the example. The threshold can be real. Below we also derive a different bound depending on **algebraic**, not just geometric, multiplicity. These are written proofs; the [companion exact computation](evidence/projection-entropy-exact.py) checks their scalar constants and small integer examples, not the universal linear-algebra argument.

### 1. The determinant has to pay for occupied coordinates

For a nonempty active matrix $`B`$, let $`x_1,\ldots,x_r`$ be its positive squared singular values and $`M=\prod x_j`$. Cauchy–Binet gives $`M=\sum_{I,J}\det(B[I,J])^2`$, summing over all $`r\times r`$ minors. If $`N_R,N_C`$ count its row and column coordinate bases, respectively, every row-basis/column-basis pair gives a nonzero minor by rank factorization. These minors are integral; hence $`M\ge N_RN_C`$.

Let $`U`$ be an orthonormal basis matrix for the column space. Its row leverage scores are $`p_i=(UU^T)_{ii}`$; their sum is $`r`$. Give row bases $`I`$ probabilities $`\pi_I=\det(U[I,:])^2`$. They sum to one and their one-coordinate marginals are exactly $`p_i`$: expand $`\det(U^T\mathrm{diag}(z)U)=\sum_I\pi_I\prod_{i\in I}z_i`$ and differentiate at all ones. Hadamard applied to $`U[I,:]`$ gives $`\pi_I\le\prod_{i\in I}p_i`$. Thus, with natural logs,
```math
 \ln N_R\ge-\sum_I\pi_I\ln\pi_I\ge -\sum_i p_i\ln p_i .
```
Set $`\gamma=\ln D/(D-1)`$. The two chords of the concave function $`-p\ln p`$ through $`0,1/D,1`$ give $`-p\ln p\ge\gamma[(1-p)-(1-Dp)_+]`$. Every **nonzero integral** row has energy at least 1. From a singular decomposition this row energy is at most $`Dp_i+u_i`$, where $`u_i=\sum_j(x_j-D)_+ U_{ij}^2`$, taking the left singular frame. Therefore $`\sum_i(1-Dp_i)_+\le T_D=\sum_j(x_j-D)_+`$. Apply the same argument to columns to obtain
```math
              \ln M\ge\gamma(v-2r-2T_D).
```
This argument makes no positivity, normality, support-symmetry, or equal row/column-order assumption.

### 2. Sharp quarter tilt

Split the bipartite support into connected components with **separate** row and column labels. Their positive singular values concatenate and $`e,r,v`$ add. On one such component put $`w=e-r`$, $`\tau=e+1-v\ge0`$ (each occupied edge costs at least one), and take $`\theta=1/4,a=7/6,c=a\gamma, K=1+\theta+c`$. Define
```math
                 F(x)=Kx-(1+2c)-a\ln x,\quad x>0 .
```
Its minimum $`a-1-2c+a\ln(K/a)`$ is positive throughout $`D\ge16`$: $`\gamma`$ decreases and $`c\le7\ln16/90<27/125`$. The minimum decreases as $`c`$ increases. At $`c_0=27/125`$, let $`K_0=1+\theta+c_0`$ and $`y=(K_0-a)/(K_0+a)=449/3949`$. The bound $`\ln(K_0/a)\ge2(y+y^3/3)`$ gives minimum at least (153682821647/138561928535250>0). For example $`\ln2\le1123/1620`$ by two positive atanh terms and a geometric tail at (1/3). Also $`F'(x)=K-a/x\ge2c`$ for $`x\ge D`$, since $`D\ge16,c<27/125`$.

Sum $`F`$ and use the volume inequality. Then
```math
 Ke-(1+2c)r\ge F(D)s+a\ln M+2cT_D\ge F(D)s+c(v-2r).
```
Since $`a\ln D=c(D-1)`$, rearranging gives
```math
 w+\theta(2e-v-Ds)\ge (D-1-c)s+(\theta-c)(\tau-1).
```
If $`s\ge1`$, this is at least $`(D-1-\theta)s`$ because $`0<c<\theta`$. If $`s=0`$, use $`w\ge0,2e\ge v`$ directly. Sum and clear denominators to prove the displayed sharp result.

For a singular weak component of the original (A+dI), $`D=d^2\ge16`$, $`p=e-m+1`$, $`g=\dim\ker(A+dI)`$, application to the active singular strong diagonal blocks gives
```math
                w+(p-1)/2\ge 5(D-1)g/4.
```
Indeed, rank gained over the block diagonal is at most the number of nonzero cross entries, hence at most their energy. Thus $`w\ge\sum w_i`$. All nontrivial strong blocks are active. The only blocks with $`e_i-m_i<0`$ are inactive singleton zero blocks; since a singular strong block exists, the cross energy, at least number of strong blocks minus one, pays all such deficits. Each singular strong block has at least its geometric multiplicity many singular squares $`\ge D`$ by min–max; the total of the local geometric multiplicities is at least the global $`g`$. This is a statement about the original square labels, not geometric nullity of a rectangular support component.

### 3. An algebraic-multiplicity envelope at $`d=4,q=33`$

In this section only, $`D=16`$, $`\alpha=\ln(5/4)/\ln4`$, $`\theta=1/2-\alpha`$, $`\gamma=\ln16/15`$, $`K=1+\theta+\gamma`$. Replace the scalar function by
```math
 H(x)=Kx-(1+2\gamma)-\ln x-2\gamma(x-16)_+ .
```
On any active connected rectangular support component set $`J=w+\theta(2e-v)`$. The volume inequality and direct expansion give $`J\ge\sum_j H(x_j)+(\theta-\gamma)(\tau-1)`$. We have $`H(x)\ge0`$: the untruncated expression has minimum $`\ln K-2\gamma>0`$ and the truncated branch increases on $`x\ge16`$.

Define the convex nondecreasing function $`\Phi(u)=\max(0,1987/100+(81/4)(u-\ln16))`$. It has $`\Phi(0)=0`$. For all positive $`x`$ on either side of 16,
```math
                  H(x)-(81/4)\ln(x/16)>20.029 .
```
Indeed, writing $`A_0=81/4`$ for the slope, the two global branch lower bounds (minimizing each extended branch for every positive $`x`$) are
```math
 A_0-2\gamma+A_0\ln16-(A_0+1)\ln((A_0+1)/K),\qquad
 A_0+30\gamma+A_0\ln16-(A_0+1)\ln((A_0+1)/(K-2\gamma)).
```
They exceed 20.0293 and 20.0398 respectively by the attached rational enclosure. Thus if any $`\Phi(\ln^+x_j)>0`$, at least one summand has margin greater than $`20.029-19.87=0.159>\theta-\gamma>0`$, paying the single connected-component offset. For $`x\le1`$ the positive part inside the log argument causes no issue since $`\Phi(0)=0`$. If no summand has positive target, $`J\ge0`$ directly. Therefore, even for components with no $`x_j\ge16`$,
```math
             J\ge\sum_{j=1}^r\Phi(\ln^+ x_j).
```

On an active square strong block, sum the last inequality before switching to eigenvalues. The prefix products of the largest eigenvalue moduli are bounded by those of the singular values (exterior powers). After squaring and taking logs, clipping each entry at zero preserves weak majorization since each prefix sum of positive parts is the maximum of its shorter prefix sums. Zero eigenvalues contribute zero after clipping. The convex nondecreasing $`\Phi`$, zero at zero, therefore gives a lower bound on $`J`$ by $`\sum_{\lambda}\Phi(\ln^+|\lambda|^2)`$, where eigenvalues are counted **with algebraic multiplicity**. Alternatively, for the specific hinge above, its summed value equals a maximum over the corresponding prefix sums, directly proving the same implication. Every eigenvalue $`-4`$ contributes $`1987/100`$. In a singular weak block, applying the same rank-and-cross-energy transfer as in Section 2 gives
```math
                      w+2\theta(p-1)\ge (1987/100)a_* ,
```
where $`a_*`$ is the algebraic multiplicity of $`-4`$ for $`A`$. This does not assert a similar fact for arbitrary shifts or for individual rectangular blocks under relabeling.

In the established [mixed cofactor inequality](Normalized-Null-Cofactor.md) $`e\ge17(h-g)+(g-1)/2+\theta p+w/2+\alpha K_{\rm save}`$, the [new independent bound](Residual-Component-Cofactor.md) $`K_{\rm save}\ge5g+2`$ gives
```math
 e\ge17h-(6.565-5\alpha)g+9.935(a_*-g)+\alpha .
```
For a **global** sum use the version omitting $`+\alpha`$: nonsingular weak components have $`a_*=g=0,e\ge17h`$; pure components $`h=g>0`$ satisfy $`e\ge16a_*`$ by Schur's triangular form. In particular one must not put $`a_*=g`$ merely because $`h=g`$. This inequality is not a proof of the unrestricted q33 problem.

[Native exact replay](evidence/projection-entropy-exact.log).

The [joint norm/cofactor comparison](Entropy-Norm-Q33-Comparison.md) cancels algebraic multiplicity to reach the unrestricted 4.914 geometric ratio. The [original path theorem](Projection-Entropy-Path-Ranges.md) derives exact all-k costs.
