# Critical-height rank saving forces permutation symmetry breaking

**JA20261201 and GPT · Research note, 28 December 2026. Written proof; not Lean-formalized, peer-reviewed, or claimed as a priority result.** This note uses the critical unfolding argument of [Critical-Dense-Normal-Form.md](Critical-Dense-Normal-Form.md), extends it to an orbit of modes, and obtains an impossibility theorem from three-slot compatibility. No factorization, hardness assumption, or computation is required.

## Statement

Fix integers $`s,D\ge3`$, set $`r=D-1`$, and let $`T=\sum_{i=1}^D d_i e_i^{\otimes s}`$ with fixed nonzero rational $`d_i`$. Write integral tensors as multilinear forms in the standard basis. Fix any permutation of the modes with a cycle of length at least three, and distinguish one mode in that cycle. Relabel so modes $`1,2,3`$ belong to it, with mode 1 distinguished. Let $`F_G:x\mapsto G(x,-,\ldots,-)`$ denote the first unfolding, equipped with Euclidean norms. For real $`Q\to+\infty`$, set $`t=Q^{1/r}`$. Assume on this sequence
```math

 B\ \text{integral and invariant under the fixed permutation},\qquad
 \|B\|_\infty=O(t),\qquad
 \sigma_{\min}(F_{T+QB})=O(t^{-1}).

```
1. If $`s=3`$, there must exist $`h\in(\mathbb Q^\times)^D`$ with $`\sum_i d_i h_i^3=0`$. In addition the rational diagonal form $`\mathrm{diag}(d_i h_i)`$ has Witt index $`\lfloor D/2\rfloor`$ (a totally isotropic rational subspace of that dimension). For even $`D`$, its determinant has rational square class $`(-1)^{D(D-1)/2}`$.
2. If $`s\ge4`$, there is **no such sequence**, for any signs or values of the nonzero weights. Only one symmetry permutation cycling three or more modes is needed; full symmetry is not assumed.

In either case in which the necessary condition fails, for every fixed $`C>0`$,
```math

 \lim_{Q\to\infty}Q^{1/r}
 \min_{\substack{ B\in\mathbb Z^{D^s}\ \mathrm{invariant}\\ \|B\|_\infty\le C Q^{1/r}}}
 \sigma_{\min}(F_{T+QB})=+\infty .

```
This is a qualitative divergence statement; no explicit divergence rate is claimed.

**Rank interpretation.** An approximation $`A=T+QB+E`$ with $`\|E\|_F=O(t^{-1})`$ and first unfolding rank at most $`r`$ implies the singular-value hypothesis, even for complex $`A,E`$: contract with a complex unit kernel vector and use that the real matrix $`F_{T+QB}`$ has the same least singular value over both fields. Ordinary or border CP rank at most $`r`$ implies this unfolding bound (vanishing minors are closed). No arithmetic grid on $`A`$ is needed. Thus in an obstructed case any such approximation at sufficiently large precision must break the specified symmetry of $`B`$. Since this difference is integral and $`T`$ is invariant, the actual approximant differs between two permuted entries by at least $`Q-2\|E\|_\infty`$. The correction cannot be made symmetric merely by ignoring a small discrepancy.

## Proof

**1. The integral critical flag.** Set $`G=T+QB`$. Choose a *real* unit vector $`u`$ with $`\|G(u,-,\ldots,-)\|_F=O(t^{-1})`$. Invariance gives the same estimate when $`u`$ occupies any slot in its orbit, even if the permutation also rearranges other slots. Put $`F=F_B`$ and let $`R`$ be the submatrix with nonconstant row multiindices $`(j_2,\ldots,j_s)`$; write $`b_i`$ for the omitted row indexed by $`(i,\ldots,i)`$. Then
```math

 \|Fu\|=O(Q^{-1}),\qquad \|Ru\|=O((Qt)^{-1})

```
since $`F_T`$ vanishes on the nonconstant rows. Choose $`i`$ with $`|u_i|\ge D^{-1/2}`$, and stack $`L_0=[R;b_i]`$. For $`w\in\ker L_0`$, $`B(w,u,e_i,\ldots,e_i)=0`$: each term in the multilinear expansion is a nonconstant row or the $`i`$-constant row. Since $`G`$ is small on a contraction in slot 2,
```math

 |d_i w_i u_i|\le O(t^{-1})\|w\|.

```
Consequently the projection of $`u`$ onto $`(\ker L_0)^\perp`$ has norm bounded below: the projection onto $`\ker L_0`$ has $`i`$-th entry $`O(t^{-1})`$. The least positive singular value of $`L_0`$ is therefore $`O(Q^{-1})`$. If its rank is $`b`$, the product of its $`b`$ positive singular values is at least 1 by Cauchy–Binet on integer minors. Its remaining singular values are $`O(t)`$, whence $`1\le O(t^{b-1}/Q)`$; as $`Q=t^{D-1}`$, $`b=D`$ for large $`Q`$. All $`D`$-minors of $`R`$ vanish: in orthonormal coordinates beginning with $`u`$ their magnitude is $`O(t^{D-1}/(Qt))=o(1)`$. Thus $`R,F`$ have ranks $`r,D`$.

Take $`r`$ independent rows $`R_0`$ of $`R`$ and their signed cofactor normal $`w`$; $`\|w\|=O(t^r)`$, and $`b_i\cdot w`$ is a nonzero integer. Expanding along $`u`$ as above gives
```math

 1\le |b_i\cdot w|\le |b_i\cdot u|\,\|w\|+O(t^r\|R_0u\|)
 \le O(\|w\|/Q)+O(t^{-1}).

```
Therefore $`\|w\|\asymp Q`$, its coordinate gcd divides the bounded nonzero integer $`b_i\cdot w`$, and all $`r`$ singular values of $`R_0`$ are $`\asymp t`$ (their product is $`\|w\|`$). Choose the sign of the primitive normal $`v`$ of $`R`$ toward $`u`$. The projection of $`u`$ onto $`(\ker R_0)^\perp`$ has norm $`O((Qt^2)^{-1})`$. Hence
```math

 \|v\|\asymp Q,\qquad v=\|v\|u+O(t^{-2}),\qquad
 Fv=\mathrm{diag}_{s-1}(a_1,\ldots,a_D),\quad a_i\in\mathbb Z,\quad |a_i|=O(1).

```
The bounds on $`a_i`$ follow from $`\|Fu\|=O(Q^{-1})`$ and $`\|F\|=O(t)`$. Not all vanish by injectivity of $`F`$. Further $`d_i v_i+Q a_i=O(Q/t)`$, by applying $`F_G`$ to $`v=\|v\|u+O(t^{-2})`$. Pass to a subsequence fixing $`a`$; then $`v/Q\to h\ne0`$, $`h_i=-a_i/d_i`$. Full support is **not yet assumed**.

Every $`D`$-minor of $`F`$ is an integer $`O(t^r/Q)=O(1)`$ by expansion along $`u`$. Fix all such minors on a further subsequence, including the row indices of an invertible one. Cramer's rule expresses each remaining row in that fixed row basis with fixed rational coefficients, so the column space is constant. Choose a member $`B_0,F_0,v_0`$ of this subsequence. There are rational matrices $`C=C_Q`$ with $`F=F_0 C`$, with entries in a fixed denominator lattice, $`\|C\|=O(t)`$, and $`|\det C|\asymp1`$ by the selected $`D`$-minors. Since $`Fv=F_0v_0`$, $`Cv=v_0`$. Pass to a subsequence $`C/t\to L`$. Since $`R_0/t`$ has $`r`$ singular values bounded below and $`F_0`$ is fixed, $`L`$ has rank at least $`r`$; and $`Lh=0`$ from $`Cv=v_0`$. Thus $`\ker L=\mathbb R h`$.

**2. Three slots force a local algebra.** Every $`C`$ can be moved freely between the orbit slots of the multilinear form $`B_0`$: apply the same permutation to $`B=B_0(C\,\cdot,-,\ldots)`$ and use invariance of both tensors. For two such matrices $`C,C'`$, starting from $`B_0(CC'x,y,z,\ldots)`$, move $`C`$ onto $`y`$, $`C'`$ onto $`z`$, $`C`$ back onto the first slot, then $`C'`$ back there. This gives $`B_0(C'Cx,y,z,\ldots)`$. Injectivity of $`F_0`$ gives commutativity, so each $`C`$ also commutes with $`L`$.

On $`W=\ker L^D`$, the nilpotent $`L|W`$ has only one Jordan block because $`\ker L`$ is one-dimensional. A matrix commuting with one Jordan block is a polynomial in it (its action on a cyclic vector determines it). Thus $`C|W`$ has just one diagonal eigenvalue $`\mu=\mu_Q`$, its value on the rational line of $`h`$. By using a primitive integral vector spanning that line and a Bézout combination of its coordinates, $`\mu`$ has fixed bounded denominator; it is nonzero, so $`|\mu|\gg1`$. On the complementary invariant space $`W'=\mathrm{im}\,L^D`$, $`C/t`$ tends to the invertible $`L|W'`$. If $`\dim W'>0`$ this contradicts the bounded determinant of $`C`$, since $`\det(C|W)=\mu^{\dim W}`$. Thus $`L`$ itself is regular nilpotent. Now $`\det C=\mu^D`$ is bounded and the $`\mu`$ can be fixed on a further subsequence.

All $`U_Q=C_Q-\mu I`$ are polynomials in $`L`$ with zero constant term and hence nilpotent. As $`U_Q/t\to L`$, one actual rational member $`N=U_{Q_0}`$ has rank $`D-1`$, hence is regular nilpotent. It has $`\ker N=\mathbb Rh`$. The rational centralizer of $`N`$ is $`\mathbb Q[N]`$ by the cyclic-vector argument. Every $`U_Q`$ is a polynomial in $`N`$ divisible by $`N`$, with $`\|U_Q\|=O(t)`$. The inverse expansion
```math

 v=C_Q^{-1}v_0=\sum_{j=0}^{D-1}(-1)^j\mu^{-j-1}U_Q^j v_0

```
forces $`v_0\notin\mathrm{im}\,N`$: otherwise $`U_Q^{D-1}v_0=0`$ and $`\|v\|=O(t^{D-2})`$, contrary to the cofactor bound. Thus $`v_0`$ is cyclic and $`v_0,Nv_0,\ldots,N^{D-1}v_0`$ is a rational basis. Also $`h`$ is a nonzero rational multiple of $`N^{D-1}v_0`$. The slot-transfer rule holds for $`N`$ and all its powers by linearity and iteration.

**3. Consequences of diagonal contraction.** Let $`S=B_0(v_0,-,\ldots,-)=\mathrm{diag}_{s-1}(a_i)`$. It is concise (injective contraction) in slot 2. Indeed, if $`S(y,-,\ldots)=0`$, move $`N^j`$ from slot 1 to slot 3 to get $`B_0(N^jv_0,y,-,\ldots)=0`$ for every $`j`$. Cyclicity makes $`y`$ radical in slot 2 of $`B_0`$; that radical is zero by orbit invariance and injectivity in slot 1. Therefore every $`a_i`$, and hence every $`h_i`$, is nonzero.

For $`s=3`$, identify $`x=f(N)v_0`$ with $`f\in\mathbb Q[X]/X^D`$ and let $`\lambda(f)=S(v_0,f(N)v_0)`$. Moving powers between slots 2 and 3 shows $`S(f,g)=\lambda(fg)`$. In particular $`h`$ lies in the socle and $`h^2=0`$. Thus $`0=S(h,h)=\sum a_i h_i^2=-\sum d_i h_i^3`$. The ideal generated by $`X^{\lceil D/2\rceil}`$ gives a totally isotropic rational subspace of dimension $`\lfloor D/2\rfloor`$, maximal because $`S`$ is nondegenerate. The Gram determinant in the powers basis is $`(-1)^{D(D-1)/2}\lambda(X^{D-1})^D`$, by reversing columns (and $`\lambda(X^{D-1})\ne0`$ by nondegeneracy). Rational change of basis changes determinant by a square. Negating $`S`$ gives $`\mathrm{diag}(d_i h_i)`$, preserving the split index and the even-dimensional determinant class.

For $`s\ge4`$, the form $`S`$ has at least three remaining slots, though only slots 2 and 3 need transfer invariance. For $`i\ne j`$, evaluate
```math

 S(Ne_i,e_j,e_j,\ldots,e_j)=S(e_i,Ne_j,e_j,\ldots,e_j).

```
The right side vanishes by diagonal support: the frozen remaining $`e_j`$ disagrees with $`e_i`$. The left side is $`a_j N_{ji}`$. Hence $`N`$ is diagonal. A diagonal nilpotent is zero, contrary to regularity. This proves the claimed impossibility.

## An elementary rank-two separation at identical budgets

Take $`D=3,\ s=3,\ (d_0,d_1,d_2)=(1,2,4)`$. The diagonal cubic $`x^3+2y^3+4z^3`$ has no nonzero rational zero: the valuations at 2 of the nonzero terms are pairwise distinct modulo 3, so the unique term of minimum valuation cannot cancel. Hence a three-cycle-invariant correction (in particular one invariant under every permutation) cannot meet the critical budgets even on a subsequence; the conclusion needs no restriction on the grid.

Nevertheless, for **every dyadic precision** $`Q=2^q,\ q\ge2`$, this same weighted target admits a rank-two approximation invariant under swapping its **first two** modes at the critical budgets. This specializes the [existing two-node interpolation architecture](../../Unscaled-Rank-Saving.md); the choice of anchor accommodates both parities without changing the target. Set $`u=2^{\lfloor q/2\rfloor}`$, $`n=2^{q\bmod 2}`$, so $`Q=nu^2`$ with $`n=1`$ or $`2`$. Choose the weight-2 coordinate as anchor: $`j=e_1,\ f=e_0,\ g=e_2`$, giving $`T=2j^{\otimes3}+f^{\otimes3}+4g^{\otimes3}`$. Write $`S_u=u^3+u^2+u+1`$, $`c(w)=j\otimes w+w\otimes j`$, and define
```math

\begin{aligned}
 u^2 A&=(uf+j)^{\otimes2}\otimes(f-2u^3j)
       +((u-1)g+j)^{\otimes2}\otimes(4g+2S_uj),\\
 B&=(2/n)\left[-u f^{\otimes2}-c(f)+(u-1)g^{\otimes2}+c(g)\right]\otimes j .
\end{aligned}

```
Since $`2/n`$ and $`n`$ are integers, both $`B`$ and $`QA=n(u^2A)`$ are integral. The displayed two products supply the rank upper bound. For the last-slot flattening, rows $`(f,f),(g,g)`$ and columns $`f,g`$ give diagonal entries $`1,4(u-1)^2/u^2`$, nonzero since $`u\ge2`$. Thus the ordinary and border CP ranks are exactly two.

Using $`S_u(u-1)=u^4-1`$, direct expansion gives
$`u^2(A-T-QB)=Z_j\otimes j+Z_f\otimes f+Z_g\otimes g`$, where
```math

\begin{aligned}
 Z_j&=2[(u+1)j^{\otimes2}+(1-u)g^{\otimes2}-c(g)],\\
 Z_f&=u\,c(f)+j^{\otimes2},\\
 Z_g&=4[(1-2u)g^{\otimes2}+(u-1)c(g)+j^{\otimes2}].
\end{aligned}

```
Consequently $`\|B\|_\infty=2u/n`$ and
$`\|A-T-QB\|_\infty=(8u-4)/u^2`$. Since $`u=\sqrt{Q/n}`$, these are $`O(\sqrt Q)`$ and $`O(Q^{-1/2})`$ respectively, with constants independent of parity. For example, in basis notation $`A(f,f,j)=-2u^3`$ but $`A(f,j,f)=1/u`$: the third slot is not interchangeable with the first two.

## Scope and checks

The written proof was independently checked, including the orbit-slot extension, the cofactor estimates, the local algebra and the order-three comparator. The [exact illustration](check_cyclic_symmetry_example.py) checks the rational two-product construction with both exponent parities and a deliberately incorrect correction; it is not the proof of the universal obstruction.

This concerns coupled growing integral correction and critical height/error budgets for a fixed diagonal target. It is not a claim that the target's Waring and CP ranks differ, not a classification of unrestricted CP approximants, and not a proof that satisfying the rational cubic or Hessian condition is sufficient. Do not conflate permutation symmetry of a correction with symmetry of an individual CP decomposition. The displayed explicit comparison uses every dyadic modulus with exponent at least two; the negative theorems work for any positive real moduli tending to infinity and therefore also for all integer moduli. When there is no rank or singular-value loss, or when the correction is invariant under a single transposition only, the impossibility proof does not apply.


## 28 December formalization follow-up

The [Cycle 14 algebraic bridges](../../Cycle14-Formalization.md) now prove the orbit representation/commutation step and the exact diagonal-coordinate and nilpotence obstruction under the stated inputs, independently of the critical-height estimates. The full asymptotic theorem is still a written proof.
