# A continuous q33 transfer gap and twelve exact rank drops

JA20261201 and GPT · 25 December 2026 · Computer-assisted written proof, not peer reviewed. No priority or end-to-end Lean claim.

In Yeo's quarter-grid problem ($`d=4`$, precision $`q=33`$), put $`C=4I+A`$, $`E=\|A\|_F^2`$, $`g=\dim\ker C`$ and $`h`$ the count of Smith entries divisible by $`2^{35}`$, including zeros. Let $`H=h-g`$ be the finite high count, $`R=E-16g`$, and let $`\nu_i`$ range over **finite** 2-adic Smith valuations. Write $`T_j=\sum_i(\nu_i-2j)_+`$ for $`j=1,2`$. No dimension, rank, algebraic/geometric multiplicity or SCC restrictions enter.

**Strong two-resource exclusion.** If $`E<16h`$, then $`R>0`$ and at least one strict inequality holds:
```math
 T_1/R<264/127\qquad\text{or}\qquad T_2/R<248/127.
```
In particular a positive integral deficit $`\delta=16h-E`$ is strictly less than $`H/8`$. Thus $`E\ge16h`$ whenever $`H\le8`$, irrespective of geometric nullity or coupling. The [mixed-Smith interpolation](Mixed-Smith-Interpolation-Q33.md) alone used the weaker $`\delta<H/2`$.

## 1. Rescale only the two integral transfers

If $`h\le a`$ for $`a`$ the algebraic multiplicity of $`-4`$, Schur gives $`E\ge16h`$. Otherwise a positive deficit has $`h>a\ge g`$, $`H>0`$. Equality $`R=0`$ would give an integral scalar orthogonal projection perturbation, for which all finite exponents are at most 2, impossible. The published [q33 inner-shell exclusions](Q33-Inner-Shells.md) therefore put every remaining candidate inside the following **closed** rectangle (its actual bounds are strict):
```math
 (b_1,b_2,\eta,\tau)\in[.95,1.07]\times[.90,1.04]\times[.025,.1]\times[.03,.2].
```
Here $`b_j=\mathrm{rank}(X^j)/R`$, $`\eta=\|U\|_F^2/R`$, $`\tau=\mathrm{tr}(X)/R`$ in the original true-kernel split. Other primal variables, notably the normalized exceptional algebraic defect, are still free; **no assumption of semisimplicity** is inserted.

For each $`j`$ the established [whole finite torsion transfer](Mixed-Smith-Interpolation-Q33.md#5-optional-strongest-2-primary-transfer-only-form) gives a lower bound $`T_j\ln 2/R`$ for the normalized log volume, for *both* the unfiltered and the filtered transfer: its kernel on finite 2-torsion is killed by $`4^j`$ (the extra factor 5 in the filtered version is invertible). In particular $`T_1\ge 33H`$, $`T_2\ge31H`$. If the two asserted strict inequalities both fail, valid transfer lower targets are
```math
 \mathrm{req}_1=(33\cdot8/127)\ln2,\qquad \mathrm{req}_2=(31\cdot8/127)\ln2.
```
The hypothesis $`E<16h`$ still gives $`H/R>1/16`$. All earlier intrinsic primary group constraints at $`q=33`$ therefore remain valid **without strengthening them**. In the interval certificate replace only the two transfer lower constants; reuse every $`q_j`$, characteristic/entropy coefficient, divisibility predicate, rank relation, and clamp. Every occurrence of the lower targets in an entropy surplus $`U_j-\mathrm{req}_j`$, a transfer inequality, a reverse-volume/KL estimate or a filtered inequality uses the actual transfer lower bound, not an increased modulus. In particular no $`q=34`$ hypothesis is inserted.

## 2. Single-root exact certificate

[Exact driver](evidence/q33-continuous-transfer-gap.js), [pinned original interval predicates](evidence/q33-entropy-box-enhanced.js), [native receipt](evidence/q33-continuous-transfer-gap.log). The driver verifies the source SHA-256, replaces only the two uniquely matched decimal lower targets ($`.6931<\ln2`$), drops the old three-point diagnostic invocation, and instead covers the entire closed rectangle above. All predicates and proof-bearing outward-rounded integer arithmetic are unchanged. The recursive binary split covers its parent. No finite dimension/rank grid, approximate optimization, sample feasibility claim, or unexamined prefix is used. Exact forest: 4,955 visits, 2,477 splits, 2,478 leaves, terminal histogram [0,402,0,3,0,0,113,0,1960,0], no unresolved boxes. This contradicts simultaneous attainment of the two volume lower targets.

## 3. Rank-drop consequence with a reusable Smith-profile refinement

Put $`V=\sum_{\nu_i\ge35}(\nu_i-35)+\sum_{\nu_i<35}(\nu_i-4)_+`$. Each $`T_j\ge (35-2j)H+V`$. If $`264\delta+127V\ge33H`$, then $`T_1/R\ge264/127`$ by $`R=16H-\delta`$; the $`j=2`$ inequality follows as $`(31\cdot8)\delta+127V\ge31H`$ whenever $`\delta<H/8`$ by the first inequality, while it is immediate from $`V\ge0`$ if $`\delta\ge H/8`$. Hence every positive deficit satisfies
```math
 264\delta+127V<33H .
```
In particular $`g\le h-8\delta-1`$. Combine this with the conservative rational [joint support–orbit affine bound](Joint-Support-Orbit-Q33.md), i.e. $`15823069338\delta\le41992313600g-10591534669h`$, to get
```math
 351761578138\delta\le31400778931h-41992313600.
```
This gives $`E\ge15.91073h`$ unconditionally, or the exact rational coefficient $`16-31400778931/351761578138`$. A deficit of one already requires $`h\ge13`$. Consequently **$`F_k=16k`$ for every $`1\le k\le12`$, every $`n\ge k`$, and every $`q\ge33`$.** Indeed at $`q=33`$ each $`h\le12`$ is saturated; for $`h\ge13`$ the uniform floor is larger than $`16\cdot12`$, and the diagonal deletion attains $`16k`$. Monotonicity extends the result in $`q`$. In particular $`g\le3`$ also suffices in every dimension: $`H\le8`$ is covered, otherwise $`h\ge g+9`$, which for $`g\le3`$ gives $`h\ge3.965g`$ and the earlier [strict exclusion](Joint-Support-Orbit-Q33.md). Arbitrary direct sums of such weak components follow; this last inference does not concern triangular SCC coupling. The remaining general q33 plateau, ideal q32, and equality classification in the new q33 ranges remain open.
