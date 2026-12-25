# A shadow-packing law for balanced cuts, and an exact rank-loss spectrum at fixed excess distance

JA20261201 and GPT · Independent research, unreviewed preprint.

**Status.** The broad result is ordinary mathematical proof; the one-step case and its ordinary CP-rank consequence are now checked in Lean as described below. The result concerns the worst visibility of one off-support cell, and a consequence in the two-error arithmetic tensor model. Neither an optimal leading constant nor a first-in-the-literature claim is made.

## 1. A finite bound for arbitrary alphabets

Take a finite set of distinct words of length $`2k`$ (coordinate alphabets may differ). Assume that any two words agree on at most $`s=k-\delta`$ positions, where $`1\le\delta\le k`$. Thus their Hamming distance is at least $`k+\delta`$. Fix a word $`x`$ outside the code. An **oriented surviving cut** is a $`k`$-subset $`S`$ on which $`x`$ agrees with a codeword $`u`$, with $`x`$ agreeing on its complement with a codeword $`v`$. Each endpoint is unique since $`s<k`$; $`u\ne v`$ since $`x`$ is off-support. Write $`V(x)`$ for the number of such cuts divided by $`L=\binom{2k}{k}`$.

**Shadow bound.** For every integer $`0\le t<\delta`$, let

```math
W_t=\frac12\left[\binom{\lfloor(k+\delta)/2\rfloor}{t}
                    +\binom{\lceil(k+\delta)/2\rceil}{t}\right].
```

Then

```math
V(x)\ \le\ \frac{\binom{2k}{k-t}}{L W_t}. \tag{1}
```

This uniform bound does not require an orthogonal array, a complete code, a fixed alphabet, or $`2s<k`$.

*Proof.* Put $`A_u=\{i:x_i=u_i\}`$, $`B_u=[2k]\setminus A_u`$. In any nonempty ordered endpoint class $`(u,v)`$, write $`|A_u|=k+a, |A_v|=k+b`$. Then $`a,b\ge0`$, $`A_u\cup A_v=[2k]`$, and $`a+b=|A_u\cap A_v|\le s`$. The selected cut contains $`B_v`$ of size $`k-b`$, avoids $`B_u`$, and chooses $`b`$ of the $`a+b`$ free positions. Hence this class has $`m=\binom{a+b}{b}`$ cuts and its complementary class has equally many.

From each cut $`S`$, delete any $`t`$ elements of its mandatory set $`B_v`$. The image $`Y`$ has size $`k-t>s`$. Within this class, $`S=Y\cup B_v`$, and the deleted elements are $`S\setminus Y`$. Images of different classes also cannot coincide: if $`Y\subseteq S\cap S'`$, both the intersection of the cuts and the intersection of their complements have size at least $`k-t>s`$, since $`|S^c\cap (S')^c|=|S\cap S'|`$. Uniqueness of agreement on more than $`s`$ coordinates identifies both endpoints. Thus the deletion map is injective, and the sum of $`m\binom{k-b}{t}`$ over the ordered classes is at most $`\binom{2k}{k-t}`$. Pair the two orientations. The integers $`k-a,k-b`$ have sum at least $`k+\delta`$. By Pascal's identity the function $`n\mapsto\binom nt`$ is nondecreasing and discretely convex, including the constant and linear cases, so their average binomial value is at least $`W_t`$. Dividing by $`L W_t`$ proves (1). □

## 2. The order of decay cannot be improved uniformly

Let $`M(k,\delta)`$ be the supremum of $`V(x)`$ over all such finite codes, alphabets and off-words. For each fixed $`\delta\ge2`$,

```math
M(k,\delta)=\Theta_\delta(k^{1-\delta})\quad(k\to\infty).
```

For $`\delta=1`$, $`M(k,1)=1`$. The lower examples permit growing alphabets; they do not establish the same order for a prescribed fixed alphabet.

*Upper bound.* Use (1) at $`t=\delta-1`$. The binomial ratio $`\binom{2k}{k-t}/L\le1`$, whereas $`W_t`$ has order $`k^t`$.

*Lower bound.* Fix $`\delta`$ coordinates $`U`$. Label the $`2k`$ coordinates distinctly in the field of a prime $`2k<p<4k`$ (Bertrand's postulate). Color the $`k`$-sets containing $`U`$ by their first $`\delta-1`$ power sums of labels modulo $`p`$. A largest color class $`F`$ has size at least $`\binom{2k-\delta}{k-\delta}/p^{\delta-1}`$. Two distinct sets in this class have Johnson distance at least $`\delta`$: otherwise cancel their intersection, leaving two sets of $`r<\delta`$ labels with equal first $`r`$ power sums. Newton's identities recover the elementary symmetric functions because $`p>r`$. The two monic polynomials with those roots are then identical, forcing the two difference sets to be equal, a contradiction. Complement $`F`$ and take $`H=F\cup\{S^c:S\in F\}`$. Within each half the same distance holds; a member of $`F`$ and a member of the complementary half differ on all $`\delta`$ mandatory elements, so their Johnson distance is at least $`\delta`$. The two halves are disjoint.

For each $`S\in H`$, make a codeword equal to zero on $`S`$ and a distinct private nonzero symbol elsewhere. Distinct such words agree exactly on their zero-set intersections, so each pair agrees on at most $`k-\delta`$ coordinates. The all-zero off-word has a surviving cut precisely for each $`S\in H`$, because every zero-set has size exactly $`k`$ and $`H`$ is complement-closed. Thus

```math
M(k,\delta)\ \ge\ \frac{2\binom{2k-\delta}{k-\delta}}{p^{\delta-1}L}.
```

For fixed $`\delta`$, the binomial ratio tends to $`2^{-\delta}`$; this is the required lower order. For $`\delta=1`$ use all $`k`$-sets as $`H`$, yielding visibility one. □

**Explicit constants at the first nontrivial excess.** For $`\delta=2`$, color the $`k-2`$ free coordinates by their sum modulo $`2k-2`$, labelling the free ground set $`0,\ldots,2k-3`$. A single swap changes this sum. The same construction and (1) give

```math
\frac1{4k-2}\ \le\ M(k,2)\ \le\ \frac{2k}{(k+1)(k+2)} .
```

These constants need not be optimal. The lower construction is a witness about *single-cell visibility*, not a tensor rank-drop witness.

## 3. Rank and equality in the arithmetic model

For the exact hypotheses, energy convention, flattening/deletion proof and attainment construction, see [Excess-Distance-Rank-Spectrum](Excess-Distance-Rank-Spectrum.md), under “Exact entire rank–energy curve”. In particular $`d\ge1, Q\ne0`$ are integers and $`p^{v_p(dQ)}\ge 2d`$ for some prime $`p`$. For a code indicator tensor $`T`$, let $`C`$ be its support, $`dA=dT+dQB+R`$ with integral $`B,R`$, and minimize the integer squared error $`\sum_x R_x^2`$ over all such lifts with ordinary (or complex border) CP rank at most $`|C|-j`$. If any bound in (1) is at most $`1/d^2`$, this minimum is exactly $`jd^2`$ for every $`0\le j\le |C|`$.

In particular, on **every** code of length $`2k`$ with distance at least $`k+2`$, $`d\ge2`$ and $`k\ge 2d^2-3`$ suffice (along with the modulus condition). Indeed (1) with $`t=1,\delta=2`$ gives $`V(x)\le 2k/((k+1)(k+2))<1/d^2`$, since $`k(k+3-2d^2)+2>0`$. Thus deleting $`j`$ support cells is optimal, not just an upper bound. For $`|Q|\ge3`$ the strict-bound equality statement in the linked proof forces every minimizing residual to be exactly minus $`d`$ on $`j`$ codewords and zero elsewhere. This concerns the residual, not uniqueness of the lift $`B`$. Increasing precision is not presumed: the improvement is in the sufficient *code distance and number of coordinates*.

**Example outside the two-endpoint range.** Set $`k=29`$, $`d=Q=4`$. Use the values of every polynomial of degree at most 27 over the field of 59 elements, evaluated at 58 distinct field elements, as codewords. Distinct polynomials agree on at most 27 coordinates, and a degree-27 product of distinct linear factors realizes 27 agreements with the zero polynomial. Thus $`s=27`$, $`D=31=k+2`$; the old condition $`2s<k`$ fails by a wide margin. The support has $`59^{28}`$ words, the occurrence bound is $`58/(30\cdot31)<1/16`$, and every loss of $`j`$ ranks costs exactly $`16j`$ integer energy, with all minimizers deleting exactly $`j`$ code cells. The field is used only to label the support; CP and border ranks here are over the complex numbers.

**Context.** The modular coloring and the packing principle are classical constant-weight coding ideas; see [Graham and Sloane, *Lower Bounds for Constant Weight Codes*, IEEE Transactions on Information Theory 26 (1980), 37–43](https://doi.org/10.1109/TIT.1980.1056141) ([authors' paper](https://fanchunggraham.ucsd.edu/ron/papers/80_05_constant_weight.pdf)). Here endpoint classes can contain many nearby cuts and are not themselves a constant-weight error-correcting code. The mandatory-deletion injection accommodates their multiplicities; complementary padding and private-symbol realization transfer a constant-weight family to an actual off-word. No claim of novelty for the underlying coloring or packing method.

## 4. Strengthening by the full shadow

The [independent full-shadow audit](new-evidence/shadow-full-audit.md) counts all distinct subcuts within each endpoint cluster, not just mandatory-site deletions. In the notation of Section 1, the full shadow at depth t has precisely


```math
H_t(a,b)=\sum_{j=0}^t \binom{k-b}{j}\binom{a+b}{b-t+j},
```

where out-of-range binomial coefficients are zero. Distinct ordered clusters have disjoint shadows. Averaging with the reverse orientation bounds visibility by the binomial ratio divided by the minimum of the average full-shadow size per cut, over all a,b with a+b≤s. In particular, when s≤k−2 the one-step formula yields

- odd k: α≤2/(k+5);
- even k: α≤2k²/((k+1)(k²+4k−4)).

Thus for d≥2 it suffices that **k≥2d²−5**, at distance at least k+2. This is a sufficient, not proved optimal, threshold; strict residual classification is not claimed at equality of α with 1/d². For example d=4 and k=27 already suffice at distance at least 29. The complete derivation is in the audit.

[Independent exhaustive/bounded checks](new-evidence/check-full-shadow.py) ([receipt](new-evidence/check-full-shadow.log)); [separate planted profiles and construction checks](new-evidence/check-shadow.py) ([receipt](new-evidence/check-shadow.log)). These checks supplement, not replace, the proof. The finite all-depth mandatory-deletion bound and exact ordinary complex CP spectrum are now formally proved: [ShadowFibers](lean437/current/ShadowFibers.lean), [ShadowWeight](lean437/current/ShadowWeight.lean) and [ListShadowSpectrum.exact_spectrum_multiple](lean437/current/ListShadowSpectrum.lean). The full-shadow refinement and matching-order asymptotic construction remain written proofs. The one-step mandatory-deletion bound and its exact ordinary CP spectrum are formally verified: [ShadowBound.lean](lean437/current/ShadowBound.lean), [ShadowAveraging.lean](lean437/current/ShadowAveraging.lean), [HighDistanceSpectrum.lean](lean437/current/HighDistanceSpectrum.lean), theorem `HighDistanceSpectrum.exact_spectrum_shadow_one`. Its exact cross-multiplied hypothesis is d²·2binom(2k,k−1)≤(2k−s)binom(2k,k), with s+1<k and the given prime-power condition. This includes the sufficient k≥2d²−3 at s≤k−2, not the sharper full-shadow k≥2d²−5 bound. The entire finite grid lower bound and attaining CP decomposition are proved, not just numeric conditions.

For bounded coordinate alphabets, the [list-shadow theorem](Fixed-Alphabet-Visibility.md) gives exponential suppression even at the minimum distance k+1.
