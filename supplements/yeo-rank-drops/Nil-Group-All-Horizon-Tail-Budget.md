# All-horizon truncated nil-group budget

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Exact elementary strengthening of the previously audited leftover-Smith and nil-power loss resources. It is a general group inequality, not an unrestricted threshold claim.

Use the same saturated generalized negative-primary quotient lattice as in the norm-aware torsion proof. Let $`\Lambda_0`$ be its saturated generalized zero-primary lattice with nilpotent integral operator $`N`$, and let $`\Lambda_j=\Lambda_0\cap\mathrm{im}_{\mathbb Q}N^j`$ of rank $`J_j`$. Write

```math
B_j=\Lambda_j/(dI+N)\Lambda_j
```

with $`d=2^b`$. The map $`B_j\hookrightarrow G_0=\mathrm{coker}(dI+N)|_{\Lambda_0}`$ is injective: $`\Lambda_j`$ is saturated invariant, and the quotient action of $`dI+N`$ is rationally invertible. Furthermore $`|B_j|=d^{J_j}`$.

Let $`G\subseteq G'`$ be the selected homocyclic group with $`H'=h-a>0`$ capped high factors, $`K=G\cap G_0`$. For $`j\ge1`$, put $`S=d^j K`$. Its generator rank is at most $`H'`$ (subgroups of finite abelian 2-groups have no larger generator rank, and images cannot increase it). Since multiplication by $`d`$ agrees with $`-N`$ in $`G_0`$, $`S`$ lies in $`B_j`$ via the above injection.

For every $`k\ge0`$, $`\Lambda_{j+k}`$ is saturated in $`\Lambda_j`$, invariant, and the quotient action of $`dI+N`$ remains rationally invertible. Thus $`B_{j+k}`$ injects into $`B_j`$. On $`B_j`$, multiplication by $`d^k`$ acts as $`(-N)^k`$; $`N^k\Lambda_j\subseteq\Lambda_{j+k}`$, so

```math
|d^k B_j|\le |B_{j+k}|=d^{J_{j+k}}.
```

As $`S`$ has generator rank at most $`H'`$,

```math
|S/d^k S|\le d^{k H'},\qquad
 |d^k S|\le |d^k B_j|.
```

Multiplying these two group orders proves

```math
\boxed{\log_2|d^jK|\le b(kH'+J_{j+k})\quad\text{for every }k\ge0.}
 \tag{1}
```

Take the minimum over any chosen finite set of horizons. The $`k=0`$ term is the old rank budget $`bJ_j`$, and the intersection of $`k=0,1`$ yields

```math
b\min(J_j,H'+J_{j+1})
 =b[J_j-(J_j-J_{j+1}-H')_+],
```

the independently audited leftover-Smith-factor bound. This proof uses only quotient orders and does not need a separate rounded-invariant-factor assumption.

## Optional exact saturation losses on each horizon

The same nil-power index construction gives an exact stronger bound at deeper levels. Define

```math
T_{j,k}=\Lambda_{j+k}/N^k\Lambda_j,\qquad
 \ell_{j,k}=\log_2|T_{j,k}/(dI+N)T_{j,k}|.
```

This is a finite group since $`N^k\Lambda_j`$ spans $`\mathrm{im}N^{j+k}`$ rationally. Both sublattices invariant, and induced $`N`$ nilpotent. The map $`d^k B_j`$ is exactly the image of $`N^k\Lambda_j`$ in the injected $`B_{j+k}`$, since multiplication by $`d`$ equals $`-N`$. Its quotient in $`B_{j+k}`$ is isomorphic to $`T_{j,k}/(dI+N)T_{j,k}`$. Therefore

```math
\log_2|d^kB_j|=bJ_{j+k}-\ell_{j,k}.
```

Consequently strengthen (1) to

```math
\log_2|d^j K|\le b(kH'+J_{j+k})-\ell_{j,k}.
 \tag{2}
```

The separate loss from $`d^jG_0`$ itself gives $`\log_2|d^jK|\le bJ_j-\ell_j`$, where $`\ell_j`$ is the earlier exact nil-power Smith loss. Intersect these bounds by taking the minimum, **do not add losses from possibly overlapping groups**.

## Effect on the norm-aware group and spectral-product resource

For $`q'=q-(j-1)b\ge b`$, the total length $`q'H'`$ of $`d^jG`$ splits into $`S`$ and the residual quotient $`D_j=d^jG/S`$. By (2),

```math
\log_2|D_j|
 \ge(q'-bk)H'-bJ_{j+k}+\ell_{j,k}.
```

The previous residual bounds give $`\log_2|D_j|\le \nu_2|f(-d)|`$ and $`\log_2|D_j|\le(q'/b)\alpha_2`$, where $`f`$ is the even-constant residual characteristic product and $`\alpha_2=\nu_2|f(0)|`$. With any existing scalar bound $`\nu_2|f(-d)|+2\alpha\alpha_2\le cX_e`$, this proves

```math
(1+2b\alpha/q')[(q'-bk)H'-bJ_{j+k}+\ell_{j,k}]\le cX_e.
```

Negative left-hand side is harmless. Under $`R=E-d^2s>0`$, $`g=(a-s)/R`$, $`E\le d^2h`$, we have $`H'/R\ge1/d^2-g`$. For horizons with $`bk\le q'`$ the replacement is conservative. Write $`z_{j+k}=J_{j+k}/R`$. The nonzero spectral-product quantity $`V=g\log d+(\alpha_2/R)\log2`$ then obeys

```math
\boxed{
 V\ge\log2\left[
 \frac{b(1-bk/q')}{d^2}
 +\frac{b^2 k}{q'}g
 -\frac{b^2}{q'}z_{j+k}
 +\frac b{q'}\frac{\ell_{j,k}}R
 \right].
 }
 \tag{3}
```

Indeed multiply the bound on $`\log_2|D_j|`$ by $`b/q'`$ and add $`bg`$, using $`\log d=b\log2`$.

For $`k=0`$, drop the loss to recover the old $`V`$ lower. For $`k=1`$ at d4, drop $`\ell_{j,1}`$ and write $`z_{j+1}=z_j-(J_j-J_{j+1})/R`$; (3) becomes the affine leftover branch independently audited earlier. The maximum of all valid bounds can feed the log-deficit resource. Without deeper rank upper bounds, the current two-power scalar solver obtains no guaranteed extra gain beyond $`k=1`$; this limitation is explicit. If deeper ranks or actual saturation defects are available, (2)–(3) yield stronger necessary constraints, not a claim of additive reuse of nil budgets.
