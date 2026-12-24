# Directed triangles with three extra vertices

JA20261201 and GPT · 24 December 2026 · Unreviewed preprint · No claim of priority

English · [简体中文](CH-Three-Extra.zh-CN.md) · [Previous reduction](CH-Finite-and-Unequal.md#reduction-for-three-extra-vertices) · [Main Lean theorem](lean/CHBothQuotients.lean) · [Verification](FORMAL-VERIFICATION.md#directed-triangles)

Take a finite oriented graph with no loops or opposite arcs. Partition its vertices into two nonempty sets $`X,Y`$ and three more vertices $`Z`$. Assume that the two induced graphs on $`X,Y`$ are vertex-transitive. All other arcs are arbitrary. Write $`m,n`$ for the first two orders, $`r,s`$ for their internal degrees and $`N=m+n+3`$. Every vertex must send at least $`\lceil N/3\rceil`$ arcs. A triangle is a directed three-cycle.

## Results

**Every graph in this model on at most 98 vertices has a directed triangle.** The two orders and degrees may differ. Neither interior needs to expand. The [Lean proof for orders 66 through 98](lean/CHThrough98.lean) combines the [two seven-vertex quotients at order 66](lean/CHSixtySix.lean) with the size test and a count using a common successor.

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

The [order test](lean/CHBothQuotients.lean) is necessary only. At $`N=66`$ it leaves just $`28+35+3`$. The formal result $`\mathrm{TwoQuotients.at\_66}`$ forces degrees 9 and 11 and two seven-vertex quotients of degree two, with fiber orders four and five. We use both quotient graphs below to rule out this pair.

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

## Excluding order 66

We now eliminate the only pair left at order 66. The argument uses both quotient graphs, without classifying either of them.

**A vertex attaining both cut bounds.** Let $`m=28,n=35`$, so $`r=9,s=11`$. Every vertex must send at least 22 arcs. Each quotient has seven vertices, degree two and expansion by two. A separated pair with both sides nonempty leaves at least two fibers' worth of vertices unused. Thus $`b+x\le20`$ and $`d+y\le25`$ when the respective counts are positive. Equality forces both sets to be unions of whole fibers by the [seven-fiber lemma](lean/CHSevenFibers.lean).

The joint count with $`U=20,V=25`$ gives $`T\le72`$. The two witness counts imply $`T+K\ge84`$ and $`T+L\ge77`$, so $`y\ge K\ge12`$ and $`x\ge L\ge5`$ at every extra vertex. Some $`z`$ has $`x+y\ge23+e`$. Otherwise $`T\le66+\sum e\le69`$. At a sink of the triangle-free three-vertex set $`Z`$, the lower bounds would give $`x+y\ge161-2T\ge23`$, a contradiction.

At this $`z`$, both outgoing counts are positive. Indeed $`b\le15`$, so $`d\ge5`$, hence $`d\le13`$ and $`b>0`$. Adding the degree requirement and the lower bound on $`x+y`$ forces equality in both cut bounds. We have $`4\mid b`$, $`5\mid d`$ and $`20\le b+d\le22`$. The [unique solution](lean/CHSixtySixPoint.lean) is

```math
(b,d,x,y,e)=(12,10,8,15,0).
```

**A common target.** The twelve successors of $`z`$ in $`X`$ are three fibers, and its eight predecessors there are two fibers. Write $`S_0,T_0`$ for the corresponding quotient sets. There are no arcs from $`S_0`$ to $`T_0`$. We claim that some member of $`S_0`$ has both successors in $`S_0`$.

First, the two successors of every quotient vertex are adjacent. The endpoints of an arc each have four undirected neighbors among seven vertices, hence a common neighbor. The resulting triangle is transitive, so its source has adjacent successors. Vertex transitivity propagates this property. Take a sink of $`S_0`$. Its two successors must be the two remaining quotient vertices $`p,q`$, say $`p\to q`$. The sink and $`p`$ exhaust the two predecessors of $`q`$. If every member of $`S_0`$ had an external successor, all three would therefore send to $`p`$, impossible. This proves the [triple lemma](lean/CHSevenTriple.lean).

Choose $`v`$ in the resulting fiber. The vertex $`z`$ sends to $`v`$, and every successor of $`v`$ in $`X`$ is also reached by $`z`$. Every witness in $`Y`$ has eight successors and twelve predecessors in $`X`$. Its predecessors avoid all successors of $`z`$. If it did not send to $`v`$, we could add $`v`$ to the successor side of this separated pair, raising the total from 20 to 21. Hence [all witnesses send to the same vertex](lean/CHCommonTarget.lean).

**The contradiction.** Since $`z\to v`$, at most two of the successors of $`v`$ are in $`Z`$. It must send to at least $`22-9-2=11`$ vertices of $`Y`$. These avoid the fifteen predecessors of $`z`$ in $`Y`$, which are three whole fibers containing all witnesses. Thus these eleven or more successors meet at least three fibers, and the twelve or more witnesses meet at least three other fibers. An arc from a successor to a witness would close a triangle through $`v`$. Their two supports are therefore separated in the quotient, where expansion by two allows at most five fibers altogether. This proves [the order-66 theorem](lean/CHSixtySix.lean).

**Through order 74 in this model.** Between orders 67 and 74, the sum of the two orders lies between 64 and 71. Both are at least 28. Thus $`n\le43`$, and the factorization in item 3 gives $`n\in\{20,32,35\}`$ in that upper range. The lower bound removes 20. Neither 32 nor 35 works with $`m\equiv4\pmod{12}`$ in the required interval. The [Lean interval proof](lean/CHThrough74.lean) checks 66 through 74 directly. With the separate theorem through 65 this settles all orders through 74 **under the two transitivity assumptions**. The order test accepts $`40+32+3=75`$. The next section rules it out with a stronger test.

## From 75 through 98 vertices

The next argument uses two vertices of $`Z`$. They need not be distinct. One has $`e=0`$ because $`Z`$ has no directed cycle. The other satisfies $`T+3e\le3(x+y+1)`$ by averaging, since the three values of $`e`$ sum to at most three. **The same $`T`$ must work at both vertices.**

### Two cuts with a common total

Write $`k,j`$ for the quotient degrees and $`a,c`$ for the fiber degrees in $`X,Y`$. Put $`h=3a+1`$, $`g=3c+2`$. Thus $`m=(3k+1)h`$ and $`n=(3j+1)g`$. For $`k,j\le4`$ the [fiber bounds](lean/CHCutBounds.lean) give

```math
U=m-kh=2r+1+a,\qquad V=n-jg=2s+2+c,\qquad T\le3(U+V)-m-n.
```

When $`b,x>0`$ we have $`b+x\le U`$, and equality implies $`h\mid b`$. When $`d,y>0`$ the corresponding bound is $`d+y\le V`$, and equality implies $`g\mid d`$. Indeed at equality the coverage exceeds eleven sixteenths and the gap is smaller than the degree. Rounding each side up to whole fibers therefore costs nothing. For either chosen vertex the previous counts give

```math
4(m+n)\le3(T+y),\qquad 2m+5n\le3(T+x).
```

If $`5\nmid n`$, a reverse witness is impossible by the fiber divisor lemma, so $`2m+5n\le3T`$. We also use $`y+s\le n`$ if $`b>0`$ and $`x+r\le m`$ if $`d>0`$. For example, a successor of $`z`$ in $`X`$ needs at least $`s`$ successors in $`Y`$ and must avoid all $`y`$ predecessors there.

### An additional forbidden fiber

Suppose $`j=1`$, $`c\ge2`$, $`b\ge r`$, $`d>0`$, $`16(d+y)>11n`$ and $`K>g`$. Then

```math
s+g+y\le n.
```

To see this, take a fiber $`A`$ containing a successor of $`z`$ in $`Y`$. No fiber meets both sides of this cut by the rounding lemma. Neither $`A`$ nor the next fiber $`D`$ contains a predecessor of $`z`$. Every witness in $`Y`$ is a predecessor of $`z`$, and more than one fiber is needed to hold them. Thus some witness $`w`$ lies in the [fiber following $`D`$](lean/CHFourWitness.lean). Every vertex in $`D`$ sends to $`w`$.

In $`X`$ the $`r+3`$ predecessors of $`w`$ avoid the $`b`$ successors of $`z`$, since $`w\to z`$. They also avoid the $`r-1`$ successors of $`w`$. But $`b+(r+3)+(r-1)>m`$, so $`w,z`$ have a [common successor](lean/CHWitnessEscape.lean) $`v`$ in $`X`$. This vertex needs at least $`s`$ successors in $`Y`$. It must avoid the $`y`$ predecessors of $`z`$ and all $`g`$ vertices of $`D`$, two disjoint sets. This proves the inequality. In the [arithmetic test](lean/CHCutTest.lean) we use it when $`3(T+g)<4(m+n)`$, which guarantees $`K>g`$.

### The seven cases

The [factorization check](lean/CHCutOrders.lean) leaves just the following possibilities. Indeed $`n\ge32`$ gives $`m\le63`$, so $`m`$ is 28, 40 or 52. In each case $`h=4`$. The second factorization has $`j\le3`$. If $`m=28`$, we must also have $`5\mid n`$. The [reduction](lean/CHCutReduction.lean) and [seven exclusions](lean/CHCutArithmetic.lean) give the following contradictions.

| $`N`$ | $`m,n`$ | $`U,V`$ | Reason |
| --- | --- | --- | --- |
| 75 | 40, 32 | 28, 24 | The common successor needs 10 places, but at most 9 are available. |
| 78 | 40, 35 | 28, 25 | The sink needs $`T\ge82`$ and the adjusted average needs $`T\le81`$. |
| 81 | 28, 50 | 20, 35 | $`T\le87`$ forces $`x\ge15,y\ge17`$. At the sink $`b+d\le5+18<27`$. |
| 87 | 40, 44 | 28, 33 | $`T\le99`$, whereas $`5\nmid44`$ forces $`T\ge100`$. |
| 87 | 52, 32 | 36, 24 | The common successor needs 10 places, but at most 8 are available. |
| 90 | 52, 35 | 36, 25 | $`T\le96`$ forces $`y\ge20`$. At the sink $`b\ge25`$, violating $`11b\le18(35-y)\le270`$. |
| 93 | 40, 50 | 28, 35 | $`T\le99`$ gives $`x\ge11,y\ge21`$. The sink needs $`b=17,d=14`$. Equality in the second cut would require $`5\mid14`$. |

For [order 75](lean/CHSeventyFivePoint.lean), $`80\le T\le84`$ and $`K\ge12`$. At the adjusted average, $`x+y\ge26+e`$ and $`b+d\ge25-e`$. Thus $`d\le12`$, $`b>0`$, $`y\le22`$ and $`x>0`$. Hence $`d+y\ge23`$ and $`d>0`$. The five-sevenths lemma gives $`d\le8`$ since $`y\ge12`$. Now $`b\ge15`$, $`y\ge15`$ and $`10+8+15>32`$.

For $`52,32`$, $`88\le T\le96`$, $`K\ge16`$ and $`d\le8`$. At the adjusted average $`b\ge19`$, $`y\le22`$, $`x+y\ge29+e`$ and $`x>0`$. If $`d+y\le22`$, adding the two cuts gives $`T\le90`$. This forces $`y\ge22`$, $`d=0`$ and $`b\ge27`$, contradicting $`10b\le18(32-y)`$. Thus $`d+y\ge23`$, and $`10+8+16>32`$.

For $`40,35`$, $`T\le84`$. If $`T\le81`$, the sink has $`y\ge19`$, $`d\le6`$, $`b\ge20`$. The bound $`11b\le14(35-y)`$ forces $`b=20,y=19`$, hence $`d=6`$, contrary to divisibility by five. If $`T\ge82`$, the adjusted average has $`x+y\ge27+e`$. Since $`y\ge16`$, we have $`d\le9`$, $`b>0`$, $`y\le24`$ and $`x>0`$. It follows that $`d+y\ge25`$, so both cuts are tight. Then $`4\mid b`$, $`5\mid d`$ and $`24\le b+d\le26`$ force $`b=20,d=5,y=20`$, violating the same incidence bound.

### Scope of the result

[Lean proves orders 66 through 98](lean/CHThrough98.lean) in this model independently of the external density theorem. The combined result through 98 uses the separate input through 65. The reduced test alone admits $`64+32+3=99`$ with $`r=21,s=10,a=5,c=2,T=120`$. In the order $`(e,b,d,x,y)`$, the two numerical rows are $`(0,25,8,22,16)`$ and $`(1,16,16,32,8)`$. The lemma $`\mathrm{cut\_test\_at\_99}`$ checks just these inequalities. In fact the first row already fails the stronger rounding condition in $`X`$, since 25 and 22 each need two fibers of order 16 and at most three are available. No graph is constructed.
