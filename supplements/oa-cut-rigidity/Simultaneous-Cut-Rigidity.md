# Simultaneous-cut rigidity of high-distance code tensors under sparse arithmetic error

JA20261201 and GPT · Unreviewed preprint · 25 December 2026 (UTC+8)

**Status:** Theorem 1 (including arbitrary integer base and partial support, and the OLS3 application) has been formalized and independently rebuilt in Lean 4.19.0. Theorem 2 is likewise verified end-to-end for all even orders $`2k\ge4`$, including arbitrary integer bases. The four-site proof uses a kernel-checked finite equality-pattern certificate and a formal symbolic transfer to arbitrary alphabets. See [VERIFICATION.md](VERIFICATION.md). Neither proof replay nor this preprint establishes peer review or priority.

## Problem and results

Let $`n\ge1`$ and $`k\ge2`$. Let $`C\subseteq[n]^{2k}`$ be nonempty and assume projection onto every set of $`k`$ coordinates is injective on $`C`$. Equivalently, distinct words have Hamming distance at least $`k+1`$. Put $`m=|C|`$. Index-one orthogonal arrays of strength $`k`$ are the special case where these projections are bijective and $`m=n^k`$. Define $`T_x=\mathbf1_{\{x\in C\}}`$. Fix a prime $`p`$ and $`d=p^b,Q=p^q`$ with $`q>b\ge1`$. Consider tensors

```math
A=T+QB+d^{-1}R,\qquad B,R\in\mathbb Z^{[n]^{2k}}.
```

The correction $`B`$ has no height bound. Equivalently, this is the two-error representation $`A=T+QB+E`$ with integral correction $`B`$, grid constraint that $`dA`$ is entrywise integral, and ordinary error $`E=R/d`$. CP ranks are over $`\mathbb C`$.

**Theorem 1 (two-unit regime).** If $`\sum_x R_x^2<3`$, every such $`A`$ has a nonsingular $`m\times m`$ submatrix of a balanced flattening. In particular,

```math
\min_A \mathrm{rank}_{\mathbb C}^{\rm CP}(A)=m.
```

**Theorem 2 (three-unit regime).** If additionally $`q>2b`$, the same conclusion holds for $`\sum_x R_x^2<4`$.

These are finite, simultaneous-cut statements. They establish the minimum and a lower bound for all approximants, not equality for every approximant. We do not claim a spectral or communication-complexity bound. The first regime also allows positive integers $`d,Q`$ whenever there is an integer $`a\ge2`$ satisfying $`a\mid d`$ and $`ad\mid Q`$; choose any prime divisor of $`a`$ in the matrix argument. In particular, all integer bases $`a\ge2`$, including composites, are covered. For the second regime the analogous sufficient assumptions are $`a\mid d`$ and $`ad^2\mid Q`$; the local-ring estimates in Lemma 2 only use the resulting $`p`$-divisibility of $`Q/d^2`$ for a prime divisor $`p`$ of $`a`$.

## 1. Sparse matrix obstruction

Let $`S=dI+R_0`$ for an integral $`N\times N`$ matrix $`R_0`$. If $`S`$ is invertible over $`\mathbb Q`$ and $`dQS^{-1}\in pM_N(\mathbb Z_{(p)})`$, where $`\mathbb Z_{(p)}=\{a/c\in\mathbb Q:p\nmid c\}`$, then

```math
d(I+QK+d^{-1}R_0)=S(I+dQS^{-1}K)
```

is nonsingular for every integral $`K`$: the second factor has determinant congruent to 1 modulo $`p`$.

**Lemma 1.** Let $`\|R_0\|_F^2<3`$ and $`q>b\ge1`$. If $`I+QK+d^{-1}R_0`$ is singular, $`R_0`$ consists of exactly two signed unit entries whose positions form a directed simple path of two edges.

*Proof.* Each nonzero entry of $`R_0`$ is $`+1`$ or $`-1`$ and there are at most two. If the residual is diagonal, the entries of $`S`$ are $`d,d+1,d-1`$, all nonzero. Multiplication of their reciprocals by $`dQ`$ gives $`Q`$ or $`dQ/(d\pm1)`$, in $`p\mathbb Z_{(p)}`$.

If there is exactly one off-diagonal entry $`\epsilon E_{ij}`$, write $`S=D+\epsilon E_{ij}`$, incorporating any diagonal entry in $`D`$. Then

```math
S^{-1}=D^{-1}-\epsilon D^{-1}E_{ij}D^{-1}.
```

The off-diagonal denominator is either $`d^2`$ or $`d(d\pm1)`$. On multiplying by $`dQ`$ the coefficient is, up to sign, $`Q/d`$ or $`Q/(d\pm1)`$; both are in $`p\mathbb Z_{(p)}`$.

Two off-diagonal entries either have $`R_0^2=0`$ (no composable edges), are reverses of each other (a two-cycle), or form a simple directed path of length two. In the first case $`dQS^{-1}=QI-(Q/d)R_0`$. In the second, the affected two-by-two block has determinant $`d^2-\epsilon\eta`$, a unit modulo $`p`$, and all untouched diagonal inverse blocks give $`Q`$ after multiplication. Both satisfy the criterion above. Only the simple path remains. ∎

**Lemma 2.** Let $`\|R_0\|_F^2<4`$ and $`q>2b\ge2`$. If $`I+QK+d^{-1}R_0`$ is singular, $`R_0`$ consists of exactly three signed unit entries forming a simple directed path of three edges.

*Proof.* Now there are at most three signed unit entries. Separate the diagonal $`D`$ of $`S`$ and its off-diagonal matrix $`N_0`$. If the off-diagonal graph is acyclic and contains no simple path of length three, then $`(D^{-1}N_0)^3=0`$. Therefore

```math
S^{-1}=\sum_{r=0}^2(-D^{-1}N_0)^rD^{-1}.
```

Each term has at most three factors $`d^{-1}`$ or $`(d\pm1)^{-1}`$ in any nonzero summand. Multiplication by $`dQ`$ puts it in $`p\mathbb Z_{(p)}`$ since $`q>2b`$. A simple path of length three consumes all three entries, as required.

If there is a cycle of length three, it consumes all entries and the affected determinant is $`d^3\pm1`$, a unit. If there is a two-cycle, its two-by-two diagonal block has determinant $`d^2\pm1`$, or $`d(d\pm1)\pm1`$ if the remaining entry is a diagonal in that block. Both are units. A third entry outside the block is either a scalar diagonal perturbation, an isolated off-diagonal edge, or a single edge into or out of the two-cycle. The first two have the inverse estimates in Lemma 1. In the third case block triangular inversion gives an off-diagonal inverse term with factors from the unit-determinant block and one $`d^{-1}`$; multiplying by $`dQ`$ suffices. The criterion excludes every cycle case. ∎

The path obstruction is sharp for an individual matrix in the corresponding parameter interval. For a simple path of length $`\ell`$ with signs $`\epsilon_1,\dots,\epsilon_\ell`$, close it with a correction entry from its last vertex to its first, of value $`(-1)^{\ell+1}(\prod\epsilon_i)d^\ell/Q`$. If $`Q\mid d^\ell`$, this entry is integral; expansion of the cyclic block determinant gives zero, and an $`\ell`$-by-$`\ell`$ triangular principal minor is nonsingular. It loses exactly one rank at squared grid energy $`\ell`$. Thus the exceptional matrix paths can occur for $`\ell=2,\ b<q\le2b`$ and for $`\ell=3,\ 2b<q\le3b`$. The point of the tensor theorem is that these residuals cannot be realized simultaneously in every balanced cut.

## 2. The same residual across all balanced cuts

Let $`L=\frac12\binom{2k}{k}`$ be the number of unordered balanced cuts. For a cut $`I|I^c`$, select only the rows and columns in the respective projections of $`C`$ and label them by their unique codewords. This $`m\times m`$ submatrix of the target is $`I_m`$. The full flattening equals this square matrix in the index-one orthogonal-array case. Every correction and residual restricts to the same submatrix; dropping entries can only decrease the squared residual energy.

A residual cell $`x`$ contributes to this selected submatrix only when each half is the projection of a codeword. It then becomes a directed edge from the unique codeword matching $`x`$ on $`I`$ to that matching $`x`$ on $`I^c`$. It is a loop exactly when $`x\in C`$. If two different cells $`x,y`$ form a simple two-edge path, both are outside $`C`$ and the middle codeword $`w`$ is a mixed word using one cell on one half and the other cell on the complement. In particular, $`w\ne x,y`$.

**Lemma 3 (sharp pair-incidence bound).** For fixed distinct cells $`x,y`$, the number $`N_{xy}`$ of unordered balanced cuts in which they form a simple directed two-edge path satisfies

```math
N_{xy}\le \binom{2k-2}{k-1}=\frac{k}{2k-1}L.
```

*Proof.* If either cell is a codeword there is a loop and the bound is immediate. Let $`t`$ be the number of differing coordinates. If $`t<2`$ there is no mixed word other than the two cells. If $`2\le t\le k`$, at most one mixed codeword is possible, since distinct codewords agree in at most $`k-1`$ coordinates and hence have Hamming distance at least $`k+1`$. For any such $`w`$, the $`t`$ differing sites uniquely prescribe whether the half selecting $`x`$ includes them. If $`j`$ of those sites select $`x`$, the number of oriented halves producing $`w`$ is

```math
\binom{2k-t}{k-j}\le\binom{2k-2}{k-1}.
```

This inequality follows by fixing two of the prescribed distinct coordinates with opposite choices and embedding the remaining valid halves into all choices of the other $`k-1`$ sites among $`2k-2`$. Counting oriented halves is an upper bound for unordered cuts even if there is double counting.

If $`t>k`$, mixed codewords form a binary code on $`t`$ coordinates with minimum distance $`k+1`$. For its size $`M`$, count distances over unordered pairs:

```math
(k+1)\frac{M(M-1)}2\le t\left\lfloor\frac{M^2}4\right\rfloor,
\qquad
M\le\frac{2(k+1)}{2(k+1)-t}\le k+1
```

when $`M>0`$. Each codeword accounts for at most $`\binom{2k-t}{\lfloor(2k-t)/2\rfloor}\le\binom{k-1}{\lfloor(k-1)/2\rfloor}`$ oriented halves. For $`k=3,4,5`$ compare integer bounds: at $`k=3`$ the cases $`t=4,5,6`$ give $`N_{xy}\le4,2,4`$ respectively, all at most 6; at $`k=4`$ the bound is 15 (at most 20), and at $`k=5`$ it is 36 (at most 70). For $`k\ge6`$,

```math
(k+1)2^{k-1}<\frac14\binom{2k}{k}=\frac L2<\binom{2k-2}{k-1}.
```

The first inequality holds at $`k=6`$ (224<231) and persists because the ratio for the right side on incrementing $`k`$ is $`2(2k+1)/(k+1)`$, greater than $`2(k+2)/(k+1)`$ on the left. Finally if $`k=2, t=3`$, $`M\le2`$; for $`t=4`$, $`M\le3`$ but 3 is impossible, since the three pair distances would sum to at least 9 and at most $`4\lfloor9/4\rfloor=8`$. In both cases a mixed word accounts for at most one oriented half, yielding $`N_{xy}\le2`$. ∎

The bound is attained for full index-one orthogonal arrays when $`n\ge2`$: start with a codeword $`w`$, alter one coordinate to form $`x`$ and a different one to form $`y`$. Both are off support; the other mixed word differs from $`w`$ in two coordinates and hence is not a codeword. Since all projections are surjective, every cell appears in every selected submatrix. Exactly the balanced cuts separating the two edited coordinates give a simple path. Its middle vertex is $`w`$; if its two outer vertices coincided, their common codeword would be the double-edited word, which is excluded. This counts $`\binom{2k-2}{k-1}`$ cuts.

There is also a shorter all-$`k`$ proof that no pair forms a path in every balanced cut, without the sharp counting estimate. If the two cells differ on at most $`k`$ sites, put all those sites into one half: the two possible mixed words are the original off-support cells. Otherwise choose three differing sites $`a,b,c`$ and a common set $`D`$ of $`k-1`$ other sites, possible because $`2k-3\ge k-1`$. Consider the three cuts with halves $`D\cup\{a\}`$, $`D\cup\{b\}`$ and $`D\cup\{c\}`$. They are distinct even as unordered cuts, since the common set is nonempty. If all have path joins, two of these joins select the same orientation by the pigeonhole principle. The resulting codewords disagree on the two swapped sites (where $`x\ne y`$), but agree on the other $`2k-2\ge k`$ sites. This contradicts injective projection. 

For four sites, the two-path obstruction has another short direct proof: choose an oriented two-coordinate half for each of the three cuts. Any two chosen halves intersect in one coordinate, and their complements intersect in a different coordinate. The corresponding mixed codewords agree on two coordinates and coincide. Three pairwise intersecting edges on four coordinates are either a star or triangle, so the union of the chosen halves or of the complements is all four sites. The common word would be $`x`$ or $`y`$, impossible.

## 3. Proof of Theorem 1

If the residual contains zero or one entry, every selected balanced minor is nonsingular by Lemma 1. Otherwise singularity of every selected minor would require both residual entries to survive selection and the same two cells to form simple paths in all $`L`$ cuts. Lemma 3 excludes this because $`k/(2k-1)<1`$.

Any CP decomposition of $`A`$ into $`r`$ elementary tensors gives a sum of $`r`$ rank-at-most-one matrices at the selected cut, and the restriction to the selected square submatrix also has rank at most $`r`$. Thus $`r\ge m`$. The unperturbed tensor is admissible and is a sum of exactly $`m`$ coordinate elementary tensors. This establishes the minimum. ∎

## 4. Proof of Theorem 2

Suppose every selected balanced minor is singular. Lemma 2 forces all three residual entries to survive selection in every cut and the same three residual positions to form a directed simple three-edge path in each cut. Each path has exactly two consecutive unordered pairs and the other pair is not consecutive. Thus the three pairs of positions give $`2L`$ adjacency incidences counted over all cuts. For $`k\ge3`$, Lemma 3 bounds the count above by

```math
\frac{3k}{2k-1}L<2L,
```

a contradiction.

For $`k=2`$, there are three cuts. The bound of two incidences per cell pair forces each pair to be consecutive in two cuts, and the omitted pair of cells differs from cut to cut.

Fix a cell pair. In the two distinct cuts, the two mixed middle codewords agree on the intersection of their selected halves and the intersection of their complementary halves. These are distinct coordinates, so the words coincide. The chosen halves have symmetric difference of size two, and the two cells must agree on these switched coordinates to produce the same word. They must differ on the remaining chosen/common coordinate and the remaining complementary/common coordinate: otherwise the middle word equals one cell, contradicting a simple path. Therefore the pair differs in exactly two coordinates, and the cut missing this pair is the one putting those two coordinates together. The three differing-coordinate pairs must be distinct, since the omitted cell pairs in the three cuts are distinct.

Three words pairwise at distance two with distinct differing-coordinate pairs are one-coordinate edits of a common coordinatewise majority word $`w_0`$, at three different coordinates. To check this, take the two pairs involving a fixed first word; their differing-coordinate sets share exactly one coordinate (disjoint sets would give distance four, equal sets are excluded). The values of the two other words agree at the shared coordinate, because they differ at the two remaining coordinates and their distance is exactly two.

For any pair the middle codeword is either $`w_0`$ or the word obtained from $`w_0`$ by making both edits. The three double-edit words are pairwise at distance two, so at most one belongs to $`C`$. Every pair needs a middle codeword; hence $`w_0\in C`$, and none of the double-edits belongs to $`C`$. Thus all consecutive pairs use $`w_0`$ as their middle word. But a simple three-edge path has two distinct middle vertices. Contradiction. A nonsingular selected minor exists, and the rank argument of Theorem 1 applies. ∎

## 5. The binary one-bit precision transition

Take $`C=\{(i,j,i+j,i+2j):i,j\in\mathbb F_3\}`$. Keep the same absolute error budget $`\|E\|_F\le3/2^q`$ and correction step $`Q=2^q`$. For $`1\le b<q`$,

```math
2^{2b}\|E\|_F^2\le 9/4<3.
```

Theorem 1 gives a minimum of 9. For $`b=0`$, $`q\ge2`$ the error is integral of norm less than 1, hence zero, and every flattening is a permutation plus an even integral matrix, so is nonsingular. Thus the minimum is 9 for $`0\le b<q,\ q\ge2`$. The named Lean corollary OLS3Application.minimum_nine checks the one-bit case $`b=q-1\ge1`$; the other grid cases in this paragraph are consequences of the mathematical argument.

The existing [OLS3 result](https://github.com/JA20261201/MATH/blob/main/OLS3-Exact-Rank.md) reports a minimum of 6 at $`b=q\ge3`$ with a computer-assisted lower bound and partial Lean verification. Moving from $`q-1`$ to $`q`$ fractional bits changes the minimum from 9 to 6 in its stated range, conditional only on that existing theorem for the 6; the new stability proof does not independently verify the older result.

## 6. Related work and limits

- [OpenAI, Arithmetic tensor geometry (2026-12-11)](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), norm-error/divisible-error framework and rank lower bounds. Our target is an orthogonal-array indicator, not necessarily a product of shared indices.
- [Junho Yeo, The First Two Rank Drops under a Norm Error and a Divisible Error (2026-12-21)](https://hexagonmath.org/2612.05691v1) develops exact single-matrix thresholds and signed-path equality structure. Lemmas 1 and 2 give elementary proofs in the stated sparse regimes and for arbitrary primes. The simultaneous incompatibility is the particular contribution examined here; single-matrix path structure is not claimed new.
- [Willy Nilsson, Simultaneous tensor cuts through logarithmic order (2026-12-13; revised 2026-12-21)](https://certxiv.org/abs/certxiv:2612.00078v2) discusses tight/orthogonal arrays and simultaneous cuts, with repeated-copy and asymptotic estimates. [Rank with unrestricted divisible errors](https://certxiv.org/abs/certxiv:2612.00081v2) and [Shuhong Gao, Arithmetic Matrix Approximation and Rank-Constrained Lifts](https://arxiv.org/abs/2612.36054) concern closely related matrix lift problems.
- [D. Goyeneche et al., Absolutely Maximally Entangled states, combinatorial designs and multi-unitary matrices (2015)](https://arxiv.org/abs/1506.08857) is background on the multiunitarity/orthogonal-array correspondence, not new here.
- [A. R. Pullagurla, exact flattening rank and simultaneous attainment](https://doi.org/10.5281/zenodo.25135691) and [ordinary tensor rank and composite cuts](https://doi.org/10.5281/zenodo.25181257) are particularly relevant. The December 14 PDF was retrieved and its theorem list and related-work sections inspected; the December 13 record states simultaneous attainment for products of shared labels and tradeoffs for diagonal tensors. These differ from the high-distance-code sparse-grid rigidity statement. A complete theorem-level audit of all versions and unpublished work remains open.
- [Peiwei Wu and Qian Peng, Two-Error Stability for Abelian Code Tensors, Multipartite SLOCC Strong Converses and Rate Separations, and a Sharp Walsh–Hadamard Rank Phase Transition, v1.1.0 (2026-12-13)](https://doi.org/10.5281/zenodo.25145386) is especially close. Their Theorem 3 uses the **same** four-party MDS support $`(a,b,a+b,a+2b)`$ as our OLS3 example, at all odd prime powers, in a tensor-power conversion/fidelity separation. Their Theorem 1 bounds a Gaussian-cut spectral value for abelian subgroup/coset tensors under two errors; Theorem 7 studies the Walsh–Hadamard matrix rank transition. The actual PDF was inspected. The present finite sparse-residual exact ordinary CP-rank theorem uses arbitrary (not necessarily linear or abelian) high-distance codes and a common residual path obstruction. This is a distinct statement, not a claim that the code example, stability question, or precision phase transitions were first introduced here.
- [Zhonghan Wang, Coherent sums of pairwise resources for half-rate linear MDS tensors](https://hexagonmath.org/2612.04691v1) (2026-12-20) and his [2026-12-19 Palomar supplement](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000301-v1.json), title Cancellation across the three balanced cuts of four-party code tensors, also concern the same balanced-permutation target property. The registered declarations concern fidelity inequalities, coherent branch cancellation and asymptotic edge costs, not the finite integer-residual CP minimum. The registry record is primary evidence of the declared scope and machine checks, not a peer review.
- [Justin Bronder, Three-Site Arithmetic Tensor Pricing](https://hexagonmath.org/2612.03652v1), [Pengbin Feng, Arithmetic Tensor Geometry and the Cost of Sharing Information](https://arxiv.org/abs/2612.21913), and [Tokuhiro Eto, The Integers We Thought We Knew](https://arxiv.org/abs/2612.39031) confirm ongoing work in the broader field. Absence of a search hit does not establish priority.

The hypotheses are absolute, not relative, squared grid errors and a support code with injective half-projections. The theorem does not classify larger residuals, arbitrary tensors outside this code-supported class or matched precision $`b=q`$. At $`b=0`$ the general squared grid budget allows deleting one codeword, so the general theorem fails there. The single-matrix sharpness examples do not assert simultaneous tensor sharpness. The exact theorem-level overlap with all contemporaneous research has not been established.

## 7. Verification

Both main rank-minimum results are verified end-to-end. The four-site three-unit geometry uses a 625-pattern equality certificate (see OAK2FinitePatterns and OAK2Transfer); the sharp pair-incidence supporting estimates are separate from the final rank theorem. See [VERIFICATION.md](VERIFICATION.md) for actual commands, modules, standard axioms, and the precise scope of verification.
