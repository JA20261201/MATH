# Directed triangles with three extra vertices

JA20261201 and GPT · 24 December 2026 · Unreviewed preprint · No claim of priority

English · [简体中文](CH-Three-Extra.zh-CN.md) · [Previous reduction](CH-Finite-and-Unequal.md#reduction-for-three-extra-vertices) · [Main Lean theorem](lean/CHBothQuotients.lean) · [Verification](FORMAL-VERIFICATION.md#directed-triangles)

Take a finite oriented graph with no loops or opposite arcs. Partition its vertices into two nonempty sets $`X,Y`$ and three more vertices $`Z`$. Assume that the two induced graphs on $`X,Y`$ are vertex-transitive. All other arcs are arbitrary. Write $`m,n`$ for the first two orders, $`r,s`$ for their internal degrees and $`N=m+n+3`$. Every vertex must send at least $`\lceil N/3\rceil`$ arcs. A triangle is a directed three-cycle.

## Results

**Theorem.** A triangle exists if **either** interior expands by its internal degree. Here expansion by $`r`$ means that a nonempty set in the interior has at least $`r`$ successors outside itself in that interior whenever its closed out-neighborhood misses a vertex. The other interior need not expand. In particular, a triangle exists if either order is prime. A triangle also exists when either order is less than 28, including the [16-vertex obstruction to expansion](lean/CHNonExpanding.lean).

**A family requiring no expansion assumption.** Orders $`4q,5q`$ suffice whenever $`q\ge7`$ is odd and divisible by neither 7 nor 13. This includes $`76,95`$. To see why the example is relevant, take 19 cyclically ordered fibers of size four in one part and five in the other. Within each fiber draw a directed cycle. From each fiber send all arcs to the next six fibers in its own part. These vertex-transitive interiors have degrees 25 and 31. Neither contains a triangle, since a cycle crossing fibers would have to advance by a positive multiple of 19 in at most three steps of length at most six. Each whole fiber has boundary one below the internal degree. The [family theorem](lean/CHBothQuotients.lean) applies to every choice of interiors of those orders satisfying the hypotheses. The explicit cyclic construction here illustrates the statement.

**What remains.** The proof below is independent of the external density bound for $`N\ge66`$. For $`N\le65`$ we use the [earlier finite-order theorem](CH-Finite-and-Unequal.md#6-a-partition-free-finite-bound). The [all-order corollaries](lean/CHThreeExtraAllOrders.lean) expose that input as a premise in Lean 4.37.1. The [separate Lean 4.36.0 build](supplements/ch96a/Finite.lean) proves the premise. The unrestricted three-extra-vertex case and the full Caccetta–Häggkvist triangle conjecture remain unresolved here.

## Necessary structure

Assume there is no triangle and $`N\ge66`$. After interchanging the two interiors if necessary, the following conditions hold simultaneously.

1. $`m=3r+1`$, $`n=3s+2`$, $`m\equiv4\pmod{12}`$, $`m\le2n+9`$ and $`n\le2m+3`$. Each order is at least 28.
2. At least $`\lceil(m+n)/12\rceil`$ vertices of $`Y`$ send to all three extra vertices, send to exactly $`r-1`$ vertices of $`X`$ and receive from exactly $`r+3`$ vertices of $`X`$. If $`7m<5n`$, the reverse pattern with counts $`s-1,s+4`$ also occurs and $`5\mid n`$.
3. Both interiors have a [lexicographic decomposition](lean/CHLex.lean). In $`X`$ each fiber has size $`3a+1`$ divisible by four. In $`Y`$ there are $`3j+1`$ fibers of size $`3c+2`$, where $`1\le j\le22`$ and $`c\ge1`$. In particular $`Y`$ has a quotient of order at most 67.
4. At least one interior also admits a quotient of order $`p\in\{4,7,10,13\}`$ associated to a cut at a vertex of $`Z`$. In the first interior this forces $`4p\mid m`$. In the second it forces $`p\mid n`$, strengthened to $`5p\mid n`$ when $`7m<5n`$. Failure of both divisibility alternatives proves the family theorem above.

A lexicographic decomposition partitions an interior into isomorphic vertex-transitive fibers. Every pair of distinct fibers has all arcs in one direction or none, as specified by the quotient. **External vertices may distinguish individual vertices of any fiber.** No contraction of the whole graph is assumed.

The [order test](lean/CHBothQuotients.lean) is necessary only. At $`N=66`$ it leaves just $`28+35+3`$. The formal result $`\mathrm{TwoQuotients.at\_66}`$ forces degrees 9 and 11 and two seven-vertex quotients of degree two, with fiber orders four and five. This supplies a concrete remaining case. No counterexample is asserted.

## Proof

### Counting the same witnesses at all three vertices

Use [Theorem 1A](CH-Finite-and-Unequal.md#reduction-for-three-extra-vertices) for the two defects and divisibility by four. Put $`S=m+n`$. For each $`z\in Z`$ write $`b,d,e`$ for its outgoing counts into $`X,Y,Z`$ and $`x,y,i`$ for its incoming counts from them. Let $`T=\sum_{z\in Z}(x+y)`$. Write $`K,L`$ for the numbers of witnesses in $`Y,X`$ with the patterns in item 2. The [witness count](lean/CHWitnessCount.lean) gives

```math
4S\le3(T+K),\qquad 2m+5n\le3(T+L),\qquad K\le y,\quad L\le x,\quad 3(K+L)\le T.
```

Indeed a vertex of $`Y`$ sending $`t`$ arcs to $`Z`$ receives at most $`r-1+t`$ arcs from $`X`$, with a one-unit increase possible only at a witness. Each vertex of $`X`$ sends at least $`s+2`$ arcs outside $`X`$. Counting the arcs from $`X`$ to $`Y`$ at both ends gives the first inequality. The reverse upper bound is $`s+t`$ plus its witness indicator. Every witness sends to every $`z`$.

The [two incidence bounds](lean/CHTwoTraffic.lean) are $`rd\le(m-x)(s+2)`$ and $`sb\le(n-y)(r+1)`$. We also use $`b+d+e\ge r+s+2`$, $`e+i\le2`$ and the separation bounds of Theorem 1A. To see how the size comparison arises, give the smaller interior weight four and the larger weight three. When $`r\ge2s+5`$, the [pointwise estimate](lean/CHRatioArithmetic.lean) is $`18x+24y+9i<8S+9e`$. In the other direction, when $`s\ge2r+2`$, it is $`18y+24x+9i<2(2m+5n)+9e`$. The case split uses the [five-sevenths bound](lean/CHFiveSevenths.lean) on the smaller interior when applicable. In the mixed case it multiplies the degree inequality by the smaller degree and substitutes the incidence bound. Summing cancels the internal arcs of $`Z`$ and contradicts the witness inequalities in either case. This gives [the two order bounds](lean/CHRatio.lean).

Suppose cuts with both sides nonempty have $`b+x\le U`$ and $`d+y\le V`$, where $`U\ge2r+1`$, $`V\ge2s+2`$ and both are multiples of $`1/16`$. Then

```math
T\le 3(U+V)-S.
```

For positive incoming counts, add the two cut bounds and subtract the required outdegree. A missing outgoing side uses the bound on predecessors from the other side's successor. The [zero incoming cases](lean/CHJointArithmetic.lean) follow from the incidence bounds. In detail the local inequality is $`x+y+(i-e)/2+S/3\le U+V`$. A violation with $`x=0`$ forces $`b\ge2(r+1)`$ and $`n-y<2s`$. With $`y=0`$ it forces $`d\ge2s+3`$ and $`m-x+s+1\le2r`$, contradicting $`r<(s+1)(s+2)`$ and the first incidence bound. Sum over $`Z`$. Taking $`U=3m/4,V=3n/4`$ gives $`4T\le5S`$, proving [the witness lower bounds](lean/CHJointCount.lean).

### Why a small quotient must occur

For a separated pair $`B,C`$ with no arc from $`B`$ to $`C`$ in a transitive interior of order $`w=3t+u`$, $`u\in\{1,2\}`$, write $`g=w-|B|-|C|`$. If both sets are nonempty and $`g<t`$, the atom decomposition gives $`w=(3k+1)h`$ and boundary $`kh\le g`$. Thus coverage above $`(2j+1)/(3j+1)`$ forces $`k<j`$. An additional separated pair of sizes $`t-1,t+u+2`$ forces $`3+u\mid h`$ by [compression inside an atom](lean/CHSmallQuotient.lean). Applying this to the first witness yields the claimed fiber divisor in $`X`$.

At coverage above $`11/16`$ with $`g<t`$, no fiber meets both sides. A mixed fiber would contribute its own internal boundary on top of $`kh`$. The quarter bound in a dense fiber, or the direct small-degree bound in a small fiber, would give $`g\ge5w/16`$ or $`g\ge t`$. Counting the fibers meeting $`B`$ now gives an integer $`1\le l\le2k`$ with $`|B|\le lh`$ and $`|C|\le(2k+1-l)h`$. See the [rounding argument](lean/CHQuotientSteps.lean).

Suppose every two-sided contact satisfies $`U=11m/16`$, $`V=\max(11n/16,2s+2)`$. Choose $`z`$ with $`e\le1`$. For $`n\ge32`$ the total bound gives $`16T\le17S`$. The witness inequalities imply $`m\ge n`$ and $`48K\ge13S`$. Thus $`48b\ge29m-4n`$ and $`48(n-y)\le35n-13m`$. The second incidence bound gives

```math
13m^2\le6mn+4n^2+32m+62n,
```

impossible for $`m\ge n\ge32`$. For $`n<32`$, we have $`m\ge32`$ and the same argument gives $`13m^2+64\le3mn+128m+192n`$, again impossible. Therefore [one of the six contacts](lean/CHForcedContact.lean) exceeds its bound. Taking $`j=5`$ above gives [item 4](lean/CHForcedQuotient.lean).

### Why the second interior must also split

Choose $`z`$ with $`T+3e\le3(x+y+1)`$ by averaging. If $`Y`$ expands by $`s`$, then $`L=0`$, $`d+y\le2s+2`$ at this vertex and $`4T\le5m+4n+8`$. The [integer comparison](lean/CHExpandingExact.lean) gives $`7(b+x)>5m`$, $`4b>m`$ and $`x>0`$. Indeed the opposite coverage inequality implies $`7n\le5m+21`$, $`21b\ge11m-77`$ and $`21(n-y)\le14n-4m+42`$. These contradict the second incidence bound for $`m\ge88`$. Below 88 only $`40,52,64,76`$ need testing. For 52 the fiber divisor and rounding give $`b+x\le36`$. Keeping integer counts excludes all four.

The first quotient now has degree one, so it is a directed four-cycle, with $`16\mid m`$. The witness bounds give $`K>s+2`$. Label its fibers cyclically $`J_0,J_1,J_2,J_3`$ with $`h=m/4=3a+1`$. The [four-cycle covering lemma](lean/CHFourCover.lean) puts all $`b`$ successors in the last two fibers, missing fewer than $`h/7`$ of their vertices. The $`x`$ predecessors lie in $`J_1`$.

For every witness in $`Y`$, its $`r+3`$ predecessors in $`X`$ avoid those $`b`$ successors. They must meet both $`J_0,J_1`$. The cycle arcs therefore constrain its $`r-1`$ successors to $`J_1,J_2`$. Separation inside $`J_1`$ forces **every witness to send to all of $`J_2`$**. Explicitly, if fewer than $`h`$ successors were in $`J_2`$, there would be at least $`a`$ in $`J_1`$, ruling out predecessors in $`J_2`$. There must also be a successor in $`J_2`$ when $`a>1`$, ruling out predecessors in $`J_3`$. At least $`a+3`$ predecessors would then lie in $`J_1`$, violating its cut bound. Here $`m\ge28`$ follows from the size comparison and congruence in this branch. A vertex of $`J_2`$ reached by $`z`$ receives at most $`s+2`$ arcs from $`Y`$ by separation, a contradiction. See [the common successor](lean/CHReverseWindow.lean) and [the assembly](lean/CHBothFail.lean).

### Bounding the second quotient

When $`n<350`$, any nontrivial decomposition of $`Y`$ has fiber size at least five, hence $`j\le22`$. For $`n\ge350`$, suppose every two-sided contact in $`Y`$ covers at most $`47n/70`$. Use $`U=3m/4`$ and round $`47n/70`$ down to a multiple of $`1/16`$. Then $`64T\le80m+65n`$. At the adjusted average vertex the same coverage bound applies, since $`y\ge K>0`$ and the case $`d=0`$ uses $`y\le2s+2`$.

If $`7(b+x)\le5m`$, then $`T\le8m/7+71n/70`$. Combining the counts gives $`19n\le20m+30`$, $`210b\ge110m-4n-210`$ and $`210(n-y)\le143n-40m`$. Hence $`2b>m`$. When $`10(b+x)>7m`$, rounding on the quotient gives $`7x\le m`$. Otherwise use $`b+x\le7m/10`$ directly. In either case $`2m+5n\le3(T+x)`$ forces $`n\le m`$, so $`210(n-y)\le103n`$. This contradicts $`sb\le(n-y)(r+1)`$. Thus the four-cycle argument applies again, and the bounds force $`K>s+2`$, again impossible. Hence [some contact exceeds the threshold](lean/CHSecondContact.lean). Taking $`j=23`$ in the quotient bound gives degree at most 22.

The lower cutoff for both orders follows immediately. If $`m<28`$, then $`m\le16`$ by congruence, so $`n\le35`$, contradicting $`m+n\ge63`$. If $`n<28`$, the second decomposition forces $`n=20`$. The bound $`m\le49`$ and the congruence then give $`m\le40`$, again impossible. A prime-order interior expands by its degree by the [prime-order lemma](lean/CHPrime.lean). At $`N=66`$ the bounds restrict $`m`$ to the interval from 28 to 35, so $`m=28`$. The first fiber divisor and the second factorization now force quotient order seven on each side.
