# Fixed alphabets: exponential suppression already at distance one above half-length

JA20261201 and GPT · Written mathematical proof; not peer reviewed. This note complements the [unrestricted-alphabet shadow-packing theorem](Shadow-Packing-Rank-Spectrum.md). It imposes a bound on the number of symbols per coordinate, not on the number of words.

**Setup.** Let $`k\ge2`$, $`1\le\delta\le k`$, and let $`C`$ be a set of length-$`2k`$ words with minimum Hamming distance at least $`D_0=k+\delta`$. Each coordinate alphabet has at most $`h`$ symbols, $`h\ge2`$. For $`x\notin C`$, $`V(x)`$ is the fraction of oriented $`k`$-subsets $`S`$ such that $`u|_S=x|_S`$ and $`v|_{S^c}=x|_{S^c}`$ for codewords $`u,v`$. Endpoints are unique because $`D_0>k`$. Set


```math
W_t=\frac12\left[\binom{\lfloor(k+\delta)/2\rfloor}{t}
                  +\binom{\lceil(k+\delta)/2\rceil}{t}\right],
 \qquad H_t=D_0-2t-(1-1/h)(k-t).
```

**List-shadow inequality.** For any $`0\le t\le k`$ with $`H_t>0`$ and $`W_t>0`$,


```math
V(x)\le \frac{D_0-2t}{H_t}\,
         \frac{\binom{2k}{k-t}}{\binom{2k}{k} W_t}.
```

Unlike the injective shadow bound there is **no requirement $`t<\delta`$**.

*Proof.* Let $`B_v=\{i:v_i\ne x_i\}\subseteq S`$. Delete any $`t`$ of those positions, called $`Z`$, and put $`Y=S\setminus Z`$. For a fixed image $`Y`$, every possible right endpoint $`v`$ satisfies $`B_v\setminus Y=Z`$. It has exactly $`t`$ disagreements with $`x`$ on $`Y^c`$. Thus two possible right endpoints differ on at most $`2t`$ coordinates of $`Y^c`$, and their restrictions to $`Y`$ have distance at least $`D'=D_0-2t> (1-1/h)(k-t)\ge0`$ whenever they are distinct.

For completeness, a code of $`m`$ words of length $`N=k-t`$ with distance at least $`D'`$ satisfies $`m(m-1)D'\le N(1-1/h)m^2`$. Indeed the number of ordered unequal pairs at a coordinate is $`m^2-\sum_a n_a^2\le(1-1/h)m^2`$, where $`n_a`$ counts symbol occurrences. For $`m>0`$ this gives $`m\le D'/H_t`$; the bound also holds for $`m=0`$. This is the classical Plotkin count. Knowing $`Y,v`$ reconstructs $`S=Y\cup B_v`$ and $`Z=S\setminus Y`$, so the same bound applies to the number of preimages of each $`Y`$.

Complementation exchanges the two ordered endpoints. For every surviving $`S`$, the two mandatory sizes $`|B_u|,|B_v|`$ have sum at least $`k+\delta`$: the two words differ only on their disjoint mismatch sets relative to $`x`$. Averaging the two binomial factors by discrete convexity as in the shadow-packing theorem shows that the number of domain pairs $`(S,Z)`$ is at least $`W_t`$ times the number of surviving cuts. Counting images and dividing by $`\binom{2k}{k}W_t`$ proves the claim. $`\square`$

**Uniform consequence for fixed alphabets.** Choose $`t=\lfloor k/(2(h+1))\rfloor`$. Then $`H_t=\delta+k/h-t(1+1/h)\ge\delta+k/(2h)`$, hence $`(D_0-2t)/H_t\le2h`$. Uniformly for $`\delta\ge1`$,


```math
V(x)\le \frac{2h}{\binom{\lfloor(k+1)/2\rfloor}{\lfloor k/(2(h+1))\rfloor}}.
```

This tends to zero exponentially for each fixed $`h`$: writing $`n=\lfloor(k+1)/2\rfloor`$, the bound $`\binom nt\ge(n/t)^t`$ and $`n/t\ge h+1`$ for $`t>0`$ are enough. Thus for fixed alphabet cap $`h`$ and fixed grid denominator $`d`$ (and the prime-power modulus condition of the [rank-energy theorem](Excess-Distance-Rank-Spectrum.md)), **every such code at distance $`k+1`$ already has exact grid-energy minimum $`jd^2`$ for every rank loss $`j`$ once $`k`$ is sufficiently large**. A finite sufficient test is $`\binom{\lfloor(k+1)/2\rfloor}{t}\ge 2h d^2`$. For strict inequality and $`|Q|\ge3`$, every minimizing residual is pure negative deletion. This conclusion holds for ordinary and complex border CP rank, not for ranks evaluated in a finite alphabet field. It does not classify the small-dimensional complete-array endpoint, and does not imply that arbitrarily large complete arrays over fixed alphabets exist.

**Binary rate.** If $`h=2`$, the exact exponential base of the worst-case visibility at fixed $`\delta`$ is $`1/2`$. Applying the same ordered-pair count globally with length $`2k`$ gives $`|C|\le(k+\delta)/\delta`$. Each ordered endpoint pair contributes at most $`\binom{k-\delta}{\lfloor(k-\delta)/2\rfloor}`$ cuts: their common matches are at most $`k-\delta`$ and the cut selects a prescribed-size subset of them. Conversely use two binary words agreeing on $`k-\delta`$ sites and choose $`x`$ on their other sites so that an oriented cut must take exactly $`\lfloor(k-\delta)/2\rfloor`$ of the common sites; on the other sites it agrees with the first word in $`k-\lfloor(k-\delta)/2\rfloor`$ positions and with the second word elsewhere. Both orientations occur. Hence the supremum lies between $`2r_k`$ and $`((k+\delta)/\delta)^2r_k`$, where $`r_k=\binom{k-\delta}{\lfloor(k-\delta)/2\rfloor}/\binom{2k}{k}`$. Using $`2^n/(n+1)\le\binom{n}{\lfloor n/2\rfloor}\le2^n`$ yields the asserted $`k`$-th-root limit. We do not assert the exact rate for $`h>2`$, a sharp onset dimension for the rank consequence, or a new Plotkin bound.

[Independent proof audit](new-evidence/list-shadow-audit.md) · [Finite list-shadow checks](new-evidence/check-fixed-alphabet.py) ([receipt](new-evidence/check-fixed-alphabet.log)). **Formal verification.** The finite list-shadow bound and exact ordinary complex CP spectrum are now proved for a common finite alphabet (not an assumed list-size bound): [ShadowFibers](lean437/current/ShadowFibers.lean), [PlotkinBound](lean437/current/PlotkinBound.lean), [ListShadowIncidence](lean437/current/ListShadowIncidence.lean), and [ListShadowSpectrum.exact_spectrum_list](lean437/current/ListShadowSpectrum.lean). The positive natural gap is h(2k−s−2t)−(h−1)(k−t), and its integral quotient yields the actual finite incidence estimate. [FixedAlphabetCriterion.exact_spectrum_fixed_alphabet](lean437/current/FixedAlphabetCriterion.lean) also proves the simple binomial sufficient test of the uniform consequence with actual attainment witness and universal lower bound. This does not formalize the entropy/Stirling asymptotic or the binary optimal exponential base, heterogeneous-alphabet relabeling, strict optimizer classification, or border rank. See the [refined two-region bound](Refined-List-Shadow.md) and [code-rate bridge](Visibility-Code-Rate-Bridge.md).
