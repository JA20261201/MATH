# All-power active Gram nil-energy cancellation

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

This supplement extends the active rational Gram estimates in [Half-Resultant-Active-Nil-Deficit.md](Half-Resultant-Active-Nil-Deficit.md) to every active kernel-complement level. It supplies additional dimension-independent necessary inequalities for the rank-drop problem. It does not, by itself, settle unrestricted precision $`q=33`$ or $`q=32`$.

## 1. Notation and the nested nil-energy identity

Let $`A\in\mathbb Z^{n\times n}`$, $`C=4I+A`$, and $`K=\ker C`$. In the orthogonal decomposition $`K\oplus K^\perp`$, write

```math
 A=\begin{pmatrix}-4I&U\\0&X\end{pmatrix}.
```

Suppose $`R=\|U\|_F^2+\|X\|_F^2>0`$. Put

```math
 A_0=\|X\|_F^2/R,\quad \eta=\|U\|_F^2/R,\quad
 \eta_0=\|U|_{\ker X}\|_F^2/R,\quad \eta_E=\eta-\eta_0.
```

Let $`Z=\ker X^n`$ denote the generalized zero-primary space, $`N=X|_Z`$, and

```math
 j_0=\mathrm{rank}N/R,\quad v_0=\|N\|_F^2/R,\quad
 \eta_N=\|U|_Z\|_F^2/R,\quad \Delta_N=j_0-v_0-\eta_N.
```

For $`j\ge1`$, define

```math
 K_j=\ker(CA^j)=K\oplus\ker X^j,\qquad E_j=K_j^\perp,
 \quad r_j=\mathrm{rank}X^j,\quad b_j=r_j/R,
 \quad \ell_j=b_1-b_j.
```

Both $`E_j`$ and $`K_j`$ are rational. Write $`D_j`$ for the Euclidean covolume of the primitive lattice $`E_j\cap\mathbb Z^n`$; reciprocity of orthogonal primitive lattices gives the same covolume for $`K_j\cap\mathbb Z^n`$. Let $`L_j=\log D_j/R`$. Let $`A_j`$ upper-bound the sum of the top $`r_j`$ squared singular values of $`X`$, divided by $`R`$; for $`j=1`$, take $`A_1=A_0`$.

The Gram matrix $`T_j=(A|_{E_j})^*(A|_{E_j})`$ is positive definite because $`\ker A\subseteq K_j`$. Set $`\theta_j=\mathrm{tr}(T_j)/R`$. Then

```math
 \theta_j\le A_j+\eta_E,\qquad \theta_1=1-\eta_0.
 \tag{1}
```

Define the active nil domain $`Q_j=Z\cap E_j=Z\ominus\ker N^j`$. The rank decomposition for the zero and nonzero primary spaces gives

```math
 \dim Q_j/R=j_0-\ell_j.
```

The orthogonal difference $`E_1\ominus E_j=\ker X^j\ominus\ker X`$ lies in $`Q_1`$. Hence $`Q_1=Q_j\oplus(E_1\ominus E_j)`$ orthogonally. In passing from $`E_1`$ to $`E_j`$, the removed squared Frobenius energy is exactly $`R(\theta_1-\theta_j)`$. The same amount is therefore removed from the nil domain. Since $`\|A|_{Q_1}\|_F^2/R=v_0+\eta_N-\eta_0`$,

```math
 \frac{\|A|_{Q_j}\|_F^2}{R}
 =v_0+\eta_N-\eta_0-(\theta_1-\theta_j)
 =v_0+\eta_N-1+\theta_j.
 \tag{2}
```

This is an identity for traces on orthogonal domain spaces; it does not assume that the generalized primary spaces of $`X`$ are mutually orthogonal.

Let $`x_i`$ be the positive eigenvalues of $`T_j`$, and write

```math
 d_j^-=\frac1R\sum_i(1-x_i)_+ .
```

The Ky Fan minimum principle applied to $`Q_j`$ and (2) gives

```math
 d_j^-\ge \Delta_N-\ell_j+1-\theta_j.
 \tag{3}
```

## 2. Rational Gram inequalities at every level

Use the scalar constants

```math
 a=\frac{34}{25},\qquad b=\frac{11}{25},\qquad
 h=\frac7{200},\qquad c=\frac{77}{50},\qquad
 S=a+b+h=\frac{367}{200}.
```

The half-resultant scalar lemma in the cited supplement states that, for $`x>0`$, $`x\ne1/2,1`$,

```math
 x-1-a\log x-b\log|x-1|-h\log|2x-1|
 \ge c(1-x)_+,
 \qquad S\log2\ge(c+1)/2.
 \tag{4}
```

For completeness, choose an integer basis $`B`$ of $`E_j\cap\mathbb Z^n`$. With $`G=B^TB`$ and $`H=B^TA^TAB`$, the polynomial $`\det(tG-H)`$ is integral with leading coefficient $`D_j^2`$; its roots are the eigenvalues of $`T_j`$. Remove all factors $`t-1`$ and $`2t-1`$ by Gauss's lemma. If $`m`$ is the multiplicity of $`1/2`$, the remaining leading coefficient is $`D_j^2/2^m`$. Each nonzero integer evaluation at $`0,1`$ and the cleared evaluation at $`1/2`$ shows that the corresponding products of nonexceptional roots, $`|1-x_i|`$ and $`|2x_i-1|`$, are at least $`2^m/D_j^2`$. The omitted half-root contribution is $`(c+1)m/2-S m\log2\le0`$; units contribute zero.

Consequently summing (4) yields

```math
 c d_j^-\le\theta_j-b_j+2S L_j.
 \tag{5}
```

For a second version, let $`\mu_j=\log\mathrm{vol}_{r_j}(X|_{E_j})/R`$, where volume is the product of positive singular values. The restriction $`X|_{E_j}`$ is injective, and

```math
 T_j=(X|_{E_j})^*X|_{E_j}+(U|_{E_j})^*U|_{E_j}.
```

Thus $`\det T_j\ge\mathrm{vol}_{r_j}(X|_{E_j})^2`$. The sum of logs of nonexceptional roots is at least $`2R\mu_j+m\log2`$. In the same scalar summation use this determinant lower instead of the constant-term lower. It gives

```math
 c d_j^-+2a\mu_j\le\theta_j-b_j+2(b+h)L_j.
 \tag{6}
```

By (1) and (3), define

```math
 B_j=1-b_1+(1+c)[\ell_j-(A_0-A_j)].
```

We obtain the all-power necessary inequalities

```math
 \boxed{c\Delta_N+(1+c)\eta_0\le B_j+2S L_j,}
 \tag{H1}
```

```math
 \boxed{c\Delta_N+(1+c)\eta_0+2a\mu_j
 \le B_j+2(b+h)L_j.}
 \tag{H2}
```

These recover the original active-domain estimates when $`j=1`$. They do not require $`X`$ to have integral entries.

## 3. Combining the actual transfer and canceling the lattice determinant

Suppose $`r_j>0`$. Let $`\lambda_j=\log\mathrm{vol}_{r_j}(X^j)/R`$ and

```math
 H_j^{\rm uni}=\frac{b_j}{2}\log(A_0/b_j),\qquad
 H_j^{\rm top}=\frac1R\sum_{i=1}^{r_j}\log\sigma_i(X).
```

Consider an unfiltered transfer bound of the established form
$`\mathcal U_j=\mathcal S_j+jH_j^{\rm uni}`$, where $`\mathcal S_j`$ bounds the normalized logarithmic stack volume on $`\mathrm{im}X^j`$. This includes the raw stack bounds used in the outer-ratio certificate. If $`\mathcal R_j`$ is the required normalized transfer target and $`\delta_j=\mathcal U_j-\mathcal R_j`$, the actual transfer and primitive right-kernel covolume imply

```math
 \lambda_j\ge jH_j^{\rm uni}-\delta_j+L_j.
 \tag{7}
```

Here the lattice determinant is subtracted from the transfer volume exactly once. Equation (7) concerns the actual unfiltered transfer bound, not an upper bound already discounted by a lattice or entropy loss.

Restrict $`X^j`$ to $`E_j`$. Its exact volume is the product of the volume of $`X|_{E_j}`$ and that of $`X^{j-1}`$ on $`X(E_j)`$, because every intermediate restriction has rank $`r_j`$. Exterior norm submultiplicativity bounds the latter log volume by $`(j-1)R H_j^{\rm top}`$. Thus

```math
 \mu_j\ge\lambda_j-(j-1)H_j^{\rm top}
 \ge jH_j^{\rm uni}-(j-1)H_j^{\rm top}-\delta_j+L_j.
 \tag{8}
```

Substitute (8) in (H2). Combine the result with (H1), assigning weight $`(a-b-h)/(2a)`$ to (H1) and $`S/(2a)`$ to the modified (H2). These weights are nonnegative and sum to one. Their coefficients of $`L_j`$ cancel exactly. We obtain

```math
 \boxed{c\Delta_N+(1+c)\eta_0\le
 B_j+S[\delta_j-jH_j^{\rm uni}+(j-1)H_j^{\rm top}].}
 \tag{H3}
```

By AM–GM $`H_j^{\rm top}\le(b_j/2)\log(A_j/b_j)`$, so any rigorously valid top-energy cap may be used on the right. That right side is increasing in $`A_j>0`$, making the substitution conservative. For $`j\ge2`$, the top-$`r_2`$ energy cap obtained from the first transfer is also valid for the top $`r_j`$ energy. For the $`q=33`$ below-plateau test the normalized target is $`\mathcal R_j=q_j\log2/16`$, $`q_j=33-2(j-1)>0`$. The same argument applies whenever the corresponding actual transfer lower is available.

Equations (H1)–(H3) are alternatives to existing lattice and nil-deficit resources: retain their intersection rather than adding the same accounting charges twice.

## 4. Optional stronger weighted reverse row

For $`j=2`$, take $`A_2`$ in this paragraph to be the **actual** energy of the top $`r_2`$ squared singular values of $`X`$, divided by $`R`$. Let $`E_{\rm bot}=A_0-A_2`$ and $`\ell=\ell_2`$. Put $`\rho=(1+c)/(2S)`$. Let $`L_N`$ be any known lower bound for $`[c\Delta_N-(1-b_1)]/(2S)`$. Then (H1) gives

```math
 L_1\ge L_N,\qquad L_2\ge L_N-\rho(\ell-E_{\rm bot}).
```

The reverse lattice bound $`L_1\ge L_2-H_2^{\rm top}`$ and (7) for $`j=1`$ yield, by a convex combination with $`t\in[0,1]`$,

```math
 \lambda_1+tH_2^{\rm top}-t\rho E_{\rm bot}
 \ge H_1^{\rm uni}-\delta_1+L_N-t\rho\ell.
 \tag{9}
```

One can upper-bound the left side using the three groups of counts $`b_1-j_0,\ j_0-\ell,\ \ell`$, in units of $`R`$, ordered by singular magnitude. For the weighted log sum, choose tangent parameters $`\alpha,k,(1+t)k+2t\rho`$ with $`0<\alpha\le k`$. The bottom linear-energy term in (9) exactly adjusts the effective bottom energy coefficient to $`(1+t)k`$. The bottom-$`j_0R`$ energy budget applies as in the [Weighted-Nil-Volume-Propagation-Q33.md](Weighted-Nil-Volume-Propagation-Q33.md) argument. The constant contribution of the last group is $`\ell[t(1+\log k)-\log(1+t+2t\rho/k)]`$. This proves another affine necessary row without imposing a common singular basis on the nil and primary spaces. If only an upper cap for $`A_2`$ is known, use (H1) and (H3) directly rather than treating that cap as an actual energy in (9).

The proof is ordinary mathematics linked to the independently checked scalar and lattice lemmas. It has not been Lean-formalized, and the present supplement is not a standalone unrestricted threshold claim.
