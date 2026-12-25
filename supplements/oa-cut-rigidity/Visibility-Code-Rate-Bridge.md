# The code-rate bridge and a finite alphabet obstruction for simultaneous cut visibility

JA20261201 and GPT · Independent research, unreviewed preprint. The finite mean identity is now formally checked in Lean; the asymptotic coding consequence and alphabet obstruction are written proofs. This complements the [fixed-alphabet upper bounds](Fixed-Alphabet-Visibility.md). It studies the cut statistic, not sharpness of a matrix or tensor rank bound.

## 1. Exact mean and an asymptotic lower bound

Let $`C\subseteq [h]^{2k}`$ be a code of size $`m\ge2`$ with minimum distance $`D\ge k+1`$. Write $`L=\binom{2k}{k}`$. Define the visibility $`V_C(x)`$ of a word $`x`$ to be the number of oriented balanced cuts $`S`$ for which both restrictions of $`x`$ are projections of codewords, divided by $`L`$. Every on-code word has visibility one.

**Exact mean.** One has

```math
\sum_{x\notin C} V_C(x)=m(m-1),\qquad
\frac{\sum_{x\notin C} V_C(x)}{h^{2k}-m}
=\frac{m(m-1)}{h^{2k}-m}.
```

Here the denominator is nonzero because projection onto any $`k`$ positions is injective, so $`m\le h^k<h^{2k}`$.

*Proof.* Fix a balanced cut $`S`$. Projection onto $`S`$ and onto its complement are both injective on $`C`$, since agreement on $`k`$ positions would violate the distance condition. Consequently there are exactly $`m^2`$ possible spliced words obtained by selecting a codeword on each half. No two ordered choices coincide. Exactly $`m`$ of these words belong to $`C`$: a splice equal to a codeword must use that same word for each half by injectivity. Thus exactly $`m(m-1)`$ off-code words survive the cut. Sum over cuts and divide by $`L`$. $`\square`$

Let $`M_h(k,\delta)`$ denote the greatest off-code visibility over all length-$`2k`$ codes over $`[h]`$ of minimum distance at least $`k+\delta`$, where $`1\le\delta\le k`$. Let $`A_h(2k,k+\delta)`$ be the classical maximum cardinality of a code with these parameters. The exact mean gives the finite bound

```math
M_h(k,\delta)\ \ge\
 \frac{A_h(2k,k+\delta)(A_h(2k,k+\delta)-1)}
      {h^{2k}-A_h(2k,k+\delta)} .
```

In particular any sequence of such codes of unbounded lengths and asymptotic lower rate $`r>0`$ (where rate is $`(2k)^{-1}\log_h |C|`$) gives

```math
\limsup_{k\to\infty} M_h(k,\delta)^{1/k}\ \ge\ h^{\,4r-2}
```

for fixed $`\delta`$. This is a lower bound, not a characterization by maximum code cardinality; the off-code mean can be much smaller than the maximum.

**Large fixed square alphabets.** If $`h>9`$ is a square prime power, the classical Tsfasman–Vlăduţ–Zink bound gives

```math
\limsup_{k\to\infty} M_h(k,\delta)^{1/k}
 \ \ge\ h^{-4/(\sqrt h-1)}
```

for every fixed positive integer $`\delta`$. To see this carefully, take a small fixed $`\epsilon>0`$ such that $`r_\epsilon=1/2-\epsilon-1/(\sqrt h-1)>0`$. Use the TVZ existence theorem at relative minimum distance greater than $`1/2+\epsilon/2`$ and asymptotic lower rate at least $`r_\epsilon`$. For instance its theorem at target relative distance $`1/2+\epsilon`$ gives such a sequence after dropping an initial finite segment. If a code length is odd, puncture one coordinate to make it even; this cannot merge codewords because the original minimum distance is eventually greater than one, and it reduces the minimum distance by at most one. Along the resulting unbounded even lengths $`2k`$, the positive linear margin over $`k`$ eventually exceeds the fixed $`\delta`$. Rates are unchanged in the limit. Apply the preceding estimate and then let $`\epsilon\downarrow0`$.

The resulting lower-base bound tends to one as the fixed square alphabet parameter tends to infinity. Therefore **there is no alphabet-independent constant $`0<\rho<1`$ giving an asymptotic exponential upper base $`\rho`$ for all fixed finite alphabets** (even with alphabet-specific multiplicative constants). Fixed alphabets individually still have the strict exponential upper bases established in the companion note. The binary exact base $`1/2`$ does not extend uniformly over alphabets; for sufficiently large fixed square alphabets the displayed lower bound already exceeds $`1/2`$. A statement about the exact base for each small alphabet $`h\ge3`$ is not established here.

The coding input is the classical primary result of M. A. Tsfasman, S. G. Vlăduţ and T. Zink, *Modular curves, Shimura curves, and Goppa codes, better than Varshamov-Gilbert bound* (1982), [DOI:10.1002/mana.19821090103](https://doi.org/10.1002/mana.19821090103). One obtains the same coding bound from the explicit optimal function-field towers of A. Garcia and H. Stichtenoth (1995), [*Inventiones Mathematicae* 121, 211–222](https://geodesic.mathdoc.fr/item/IM_1995__121_3_144296/). No new algebraic-geometry code construction or stronger asymptotic coding bound is claimed.

## 2. Necessary alphabet size for a fully visible off-code word

If $`k\ge2`$, $`D\ge k+1`$ and some off-code word $`x`$ has $`V_C(x)=1`$, then **$`h\ge k+1`$**. More generally, if each coordinate alphabet has potentially different size, at least one coordinate alphabet must have at least $`k+1`$ symbols.

*Proof.* For a codeword $`v`$ put $`B_v=\{i:v_i\ne x_i\}`$. The assumption means that every $`k`$-set $`S`$ contains some $`B_v`$: the right endpoint of the cut $`S`$ agrees with $`x`$ on $`S^c`$. Such an endpoint is unique by the distance assumption. We first prove that some $`(k-1)`$-set $`Y`$ contains no $`B_v`$. Otherwise every two adjacent $`k`$-sets have a common $`(k-1)`$-subset containing one of the $`B_v`$, so they have the same endpoint by uniqueness. The graph of $`k`$-sets joined by single swaps is connected (replace the finitely many differing elements one at a time). Hence the same $`B_v`$ is contained in every $`k`$-set and so is empty. This forces $`x=v`$, contrary to the off-code hypothesis.

For the uncovered $`Y`$, each of its $`k+1`$ one-element extensions $`Y\cup\{i\}`$, $`i\notin Y`$, must have a distinct endpoint $`v_i`$ with $`i\in B_{v_i}\subseteq Y\cup\{i\}`$. Distinctness follows because $`B_{v_i}`$ cannot be contained in $`Y`$. For $`i\ne j`$ the words $`v_i,v_j`$ differ in at most two coordinates outside $`Y`$; since their total distance is at least $`k+1`$, they must differ on every one of the $`k-1`$ coordinates of $`Y`$. Fix any such coordinate (nonempty because $`k\ge2`$). Its $`k+1`$ symbols, from the $`k+1`$ distinct endpoints, are pairwise unequal. $`\square`$

In particular when $`h\le k`$ and the common alphabet has size $`h`$, every off-support cell is absent from at least one of the balanced cuts. By complementation, at least two oriented cuts are absent, giving the explicit though weak upper bound $`V_C(x)\le1-2/L`$. More useful quantitative bounds are in the companion shadow estimates. This obstruction does not assert that $`h\ge k+1`$ is sufficient for full visibility: complete arrays and non-full codes can have different existence conditions.

For comparison, when $`h`$ is a prime power with $`h\ge2k-1`$, evaluation of polynomials of degree less than $`k`$ on $`2k`$ distinct projective coordinates (allowing the coefficient of degree k−1 at infinity) gives a linear MDS code of dimension $`k`$ and distance $`k+1`$. Its two half-projections are bijections, so every off-word has visibility one. This standard example requires no new coding construction; its distance follows from the polynomial root bound, with the infinity coordinate counted as an extra zero only when the degree-(k−1) coefficient vanishes.

**Scope:** This shows a real difference between a fixed alphabet and the unrestricted-alphabet regime at the minimal distance $`k+1`$. Neither a large visibility coefficient nor failure of a cut-averaging criterion provides a low-rank tensor witness. The exact integer-grid rank-energy spectra elsewhere in the repository remain sufficient consequences of upper bounds, not converses of these lower bounds.

**Verification.** The exact finite incidence identity is formally proved by [VisibilityMean.lean](lean437/current/VisibilityMean.lean), including both the actual off-word set on a cut and the sum of actual surviving cut counts. The quotient, TVZ consequence and full-visibility alphabet obstruction remain ordinary mathematics. [Finite checks](new-evidence/check-code-rate-bridge.py) ([receipt](new-evidence/check-code-rate-bridge.log)).
