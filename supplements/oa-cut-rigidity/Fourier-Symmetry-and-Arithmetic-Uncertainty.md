# Structural rigidity at all congruence precisions: Fourier symmetry, uncertainty, and kernel height

JA20261201 and GPT · Written mathematical proof and exact finite checks. Not peer reviewed or claimed Lean formalized in this note.

Consider the arithmetic two-error model $`X=T+QB+R/d`$, with $`T`$ the indicator of a length-$`2k`$ projection-injective code $`C`$, $`n=|C|`$, positive integer $`d`$, integer $`Q`$ with $`|Q|\ge2`$, and integral $`B,R`$. Put $`E=\sum_x R_x^2`$. Projection-injective means projection onto every $`k`$ coordinates is injective on $`C`$; thus each balanced flattening has a selected identity minor for $`T`$. All rank statements below apply over the complex numbers, with border rank where specified.

## 1. Exact rigidity of translation-invariant lifts, at any modulus

Let $`h`$ be a prime power of characteristic $`p`$. Suppose $`C`$ is a linear $`k`$-dimensional subspace of $`G=\mathbb F_h^{2k}`$ and a full projection-injective code, so $`n=h^k`$ and $`|G|=n^2`$. Assume the **actual lift $`X`$** is invariant under translations by $`C`$. No separate invariance of the input correction or residual is assumed. Define the normalized Fourier transform by
```math
\widehat f(y)=\frac1n\sum_{x\in G}f(x)\chi(\langle x,y\rangle),
 \quad \chi(t)=e^{2\pi i\mathrm{Tr}_{\mathbb F_h/\mathbb F_p}(t)/p}.
```
This is unitary; its inverse uses the conjugate character. It acts by invertible one-coordinate transforms and hence preserves CP and border CP ranks. The trace pairing is nondegenerate. Character orthogonality shows $`\widehat T`$ is exactly the indicator of $`C^\perp`$, of cardinality $`n`$, and translation invariance shows $`\widehat X`$ vanishes off $`C^\perp`$. Here the trace annihilator is the ordinary linear dual, since $`C`$ is closed under multiplication by field scalars. The dual is projection-injective: a dual word vanishing on $`k`$ coordinates is supported on their complement, and orthogonality to the surjective projection of $`C`$ onto that complement forces it to be zero. For any tensor supported on this dual code its rank and border rank both equal the number of its nonzero entries, by the selected diagonal minor and the coordinate product decomposition.

**Theorem.** If $`X`$ is invariant as above and its ordinary or border CP rank is at most $`n-j`$, then
```math
E\ge jd^2.
```
This holds for every $`d\ge1`$ and $`|Q|\ge2`$, not only high precision.

*Proof.* Set $`W=dQ`$. Since $`dX-dT`$ is constant on each $`C`$-coset, the residue class of the integral $`R`$ modulo $`W`$ is constant there. For each coset choose an integer representative minimizing its absolute value (choose one sign deterministically in a tie). Replacing all its entries by this representative gives an invariant residual $`R'`$ with $`E'=\sum_x (R'_x)^2\le E`$. The correction $`B'=(dX-dT-R')/W`$ is integral and invariant. It leaves $`X`$ unchanged.

For $`y\in C^\perp`$, Fourier transforming an invariant integer tensor gives a sum over the coset representatives, with no normalization remaining, since each coset contributes $`n`$ equal summands. Thus $`\widehat R'(y),\widehat B'(y)\in\mathbb Z[\zeta_p]`$, algebraic integers. If a frequency $`y\in C^\perp`$ is absent from $`\widehat X`$, the exact relation is
```math
\widehat R'(y)=-d\big(1+Q\widehat B'(y)\big).
```
The factor in parentheses is a nonzero algebraic integer: otherwise $`\widehat B'(y)=-1/Q`$, a nonintegral rational number. The absent frequencies form a set $`S`$ of size at least $`j`$, stable under multiplication by nonzero elements of the prime field, because the Fourier values of the rational grid tensor at those frequencies are Galois conjugate up to the same rational normalization. Every nonzero orbit has size $`p-1`$ and consists of the conjugates obtained by $`\zeta_p\mapsto\zeta_p^a`$. The zero frequency is rational, so if absent its $`|\widehat R'(0)|`$ is at least $`d`$. For each nonzero absent orbit the product of the conjugates of $`1+Q\widehat B'(y)`$ is a nonzero integer norm. The arithmetic-geometric mean inequality for their squared absolute values gives orbit contribution at least $`(p-1)d^2`$. This includes characteristic two, where the characters are real signs and the norm simply gives an absolute integer bound. By Parseval, $`E\ge E'=\sum_y|\widehat R'(y)|^2\ge |S|d^2\ge jd^2`$. $`\square`$

**Classification at equality.** If $`E=jd^2`$, then $`|S|=j`$, all frequencies outside $`S`$ of $`\widehat R'`$ are zero, and all conjugates of $`\widehat R'(y)/d`$ at $`y\in S`$ have modulus one by equality in the norm argument. Let $`z=\widehat R'(y)/d`$. Then $`z+1`$ is a multiple of $`Q`$ in the ring of algebraic integers. If $`|Q|\ge3`$ and $`z+1\ne0`$, the nonzero algebraic integer $`(z+1)/Q`$ would have all conjugates of modulus at most $`2/|Q|<1`$, impossible by its integer norm. Hence $`z=-1`$ on $`S`$. Therefore
```math
R'=-d\,\mathcal F^{-1}(1_S),\qquad |R'_x|\le dj/n\le d.
```
Since this bound is strictly less than $`|W|/2`$, no tie in the centered residual choice occurs. Equality $`E'=E`$ forces the original $`R=R'`$. Thus for $`|Q|\ge3`$ all invariant minimizing residuals are exactly these Fourier deletions, for Galois-stable sets $`S`$ of size $`j`$ for which $`d\,\mathcal F^{-1}(1_S)`$ is integral. Conversely each such set realizes equality with $`B=0`$ and $`X=T-\mathcal F^{-1}(1_S)`$.

For $`|Q|=2`$ the same norm argument implies $`z=-1`$ or $`+1`$: if $`z+1\ne0`$, all its conjugate absolute values must equal two and in particular $`z=+1`$. Signs are constant on each Galois orbit. This is a necessary signed-Fourier description of the centered minimizer, not a claim that arbitrary mixed signs lift integrally. For $`j<n`$ there are no ties because $`dj/n<d=|W|/2`$; at $`j=n`$ the original residual may also differ by individual sign ties. Uniform positive signs can be realized whenever the usual negative-sign deletion can, by taking $`B=-\mathrm{sgn}(Q)T`$ and $`R=d\,\mathcal F^{-1}(1_S)`$, so $`X=-T+\mathcal F^{-1}(1_S)`$.

For concreteness, the earlier [Fourier witnesses](High-Precision-Uniform-Spectrum.md) show attainment for every $`j`$ in characteristic two whenever $`n\mid d`$, for prime-field-scalar stable sets in odd characteristic whenever $`n\mid d`$, and for additive subgroups $`S`$ whenever $`n\mid d|S|`$. Hence these are **exact optima within the invariant class at all moduli**, whereas the earlier global high-precision theorem remains needed to certify their optimality without invariance.

## 2. Modular uncertainty for Fourier sparsity, without symmetry

Let $`G`$ now be any finite abelian product group of size $`M`$, not necessarily the field group. For an integer function $`f:G\to\mathbb Z`$ and a prime $`\ell`$ with nonzero reduction $`\bar f`$ modulo $`\ell`$, let $`r_F(f)`$ be its complex Fourier-support size. Then
```math
r_F(f)\,|\mathrm{supp}\bar f|\ge M. \tag{1}
```
Indeed, the integer convolution matrix with entries $`f(x-y)`$ has complex rank $`r_F(f)`$ by diagonalization in the character basis. Its rank after reduction modulo $`\ell`$ cannot exceed its complex rank (an invertible modular minor is nonzero integrally). Pick a basis of its modular column space consisting of translated columns. Each has exactly $`|\mathrm{supp}\bar f|`$ nonzero entries. Their supports jointly cover all of $`G`$, since the full family contains all translates of a nonzero function and each column is in the span of the basis. Counting the union gives (1). This proof does not presume a characteristic-$`\ell`$ Fourier transform. It is an elementary modular variant of the classical finite-group support-product inequality (see D. Donoho and P. Stark, [*Uncertainty Principles and Signal Recovery*](https://doi.org/10.1137/0149053), 1989; R. Meshulam, [*An uncertainty inequality for finite abelian groups*](https://arxiv.org/abs/math/0312407), 2006). No improvement to the classical complex support-product bound itself or a priority claim is made.

Apply (1) to the arithmetic grid tensor, identifying each coordinate alphabet with a finite abelian group of the same size. Projection injectivity gives $`M\ge n^2`$, because both halves of every balanced cut have alphabet products at least $`n`$. Suppose the Fourier-support size of $`X`$ is $`r_F`$ with $`0<r_F<n`$.

- If not every $`R_x`$ is divisible by $`d`$, choose a prime $`\ell\mid d`$ and $`a=\min_{x:R_x\ne0}v_\ell(R_x)<v_\ell(d)`$ with this property. The grid function $`f=dX/\ell^a`$ is integral and reduces modulo $`\ell`$ to $`R/\ell^a`$, a nonzero reduction. Its Fourier-support size is $`r_F`$. Each nonzero reduced cell costs at least $`\ell^{2a}`$ energy. Therefore $`E\ge\ell^{2a}M/r_F\ge M/r_F`$.
- If every $`R_x`$ is divisible by $`d`$, then $`X`$ itself is integral. Choose any prime $`\ell\mid Q`$. If the reduction of $`X`$ is nonzero, its support is contained in the union of $`C`$ and the nonzero support of $`R/d`$, which has at most $`E/d^2`$ cells. Equation (1) gives $`E\ge d^2(M/r_F-n)`$. If the reduction is zero, each codeword needs a nonzero integer $`R_x/d`$ in order to cancel the target $`1`$ modulo $`\ell`$, so $`E\ge nd^2`$.

In particular
```math
E\ge\min\{M/r_F,\ d^2(M/r_F-n),\ nd^2\}. \tag{2}
```
The case $`r_F=0`$ means $`X=0`$ and also needs $`E\ge nd^2`$. If $`1\le j<n`$ and $`jd^2\le M/(n-j)`$, no lift with at most $`n-j`$ Fourier coordinate atoms can beat $`jd^2`$. With strict inequality in that condition it cannot even attain $`jd^2`$: for $`r_F\le n-j`$, the second expression in (2) is at least $`d^2(n^2/(n-j)-n)>jd^2`$, as is the third. The condition is meaningful for fixed $`d,j`$ and large $`n`$; it holds even at weak or matched modulus.

This theorem concerns actual Fourier sparsity, **not ordinary CP rank**. A general product tensor can have Fourier support of size $`M`$, so (2) does not imply the analogous global CP statement. It rules out rank-saving constructions using relatively few Fourier coordinate atoms, even if those frequencies lie outside the dual code.

## 3. Required asymmetry for arbitrary actual rank-saving lifts

Return to the linear full code of section 1. Suppose the actual tensor $`X`$ is invariant under some additive subgroup $`H\subseteq C`$, without assuming full invariance. Since $`T`$ is invariant, the residue of $`R`$ modulo $`W`$ is constant on the free translation orbits of size $`|H|`$. Centering separately on these orbits does not increase energy. If $`E<|H|`$, every centered residue is zero, since one nonzero orbit would cost at least $`|H|`$. This would imply $`X=T+QB'`$ with integral $`B'`$ and selected balanced minors $`I+QK`$. Reducing modulo a prime divisor of $`Q`$ proves their nonsingularity. Consequently every actual ordinary or complex border CP rank-saving lift has **$`E\ge|H|`$ for every translation stabilizer subgroup $`H\subseteq C`$**. In particular a cheap rank saving cannot retain a large translation stabilizer. This argument is separate from Fourier sparsity.

## 4. Kernel structure of an arbitrary cheap rank loss

For any projection-injective target, in any balanced cut its selected scaled minor has the integral form
```math
S=d I_n+F+dQ K,
```
with $`\|F\|_F^2\le E`$. If an actual CP or border rank loss of at least $`j`$ occurs, every such matrix has rank at most $`n-j`$. Two necessary conditions on these kernel spaces follow.

**Integer kernel height.** For an integer nullvector $`z\ne0`$, $`Fz\equiv-dz\pmod{dQ}`$ entrywise. Thus
```math
E\ge d^2\frac{\sum_i\mathrm{dist}(z_i,Q\mathbb Z)^2}{\sum_i z_i^2}.
```
This follows from the coordinatewise lower bound on $`|(Fz)_i|`$ and $`\|Fz\|^2\le\|F\|_F^2\|z\|^2`$. In particular $`E<d^2`$ forces every nonzero integer nullvector in every balanced cut to have $`\|z\|_\infty>|Q|/2`$, including the primitive integer nullvectors which exist for a singular integral matrix. Also, if the kernel in even one balanced cut contains $`j`$ mutually orthogonal nonzero integer vectors each of height at most $`|Q|/2`$, then $`E\ge jd^2`$ by summing the same estimates on their unit-normalized versions and the Frobenius inequality for an orthonormal family. These are necessary arithmetic complexity conditions, not assertions that high-height kernel vectors suffice for rank loss.

**Character kernel obstruction without translation invariance.** Label the $`n`$ codeword indices of one selected minor by any finite abelian group of order $`n`$. Suppose $`t`$ distinct character columns $`w_\eta`$ of that index group belong to the right kernel of $`S`$. For each row index $`i`$ and killed character,
```math
(F w_\eta)_i=-d\,w_\eta(i)\big(1+Q u_{\eta,i}\big),
 \qquad u_{\eta,i}=(K w_\eta)_i/w_\eta(i).
```
All $`w_\eta(i)`$ are unit roots; $`u_{\eta,i}`$ is an algebraic integer in the cyclotomic splitting field of the index group. The factor $`1+Q u_{\eta,i}`$ is nonzero for the same reason as in section 1. Because $`S`$ is integral, the set of all killed characters is Galois-stable; one may enlarge the supplied $`t`$ characters to their orbits. Each conjugate occurs equally often in a field-norm product along the orbit. Norm and arithmetic-geometric mean therefore give, for each row, squared sum over the killed characters at least $`t d^2`$. Character orthogonality gives $`\sum_\eta \|F w_\eta\|^2=n\|F\|_F^2`$ (each character column has norm $`\sqrt n`$). Summing rows yields **$`E\ge t d^2`$**. In particular cheaper-than-deletion loss $`j`$ precludes $`j`$ character kernel columns in even one balanced cut, regardless of any symmetry of the lift.

The ordinary norm inequalities, Fourier diagonalization, and roots-of-unity integrality used here are classical. The stated consequences use the integral grid congruence, and distinguish actual tensor rank conditions from restrictions on Fourier-atom constructions.
