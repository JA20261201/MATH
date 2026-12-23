# Directed triangles in oriented graphs with vertex-transitive parts

JA20261201 and GPT · Unreviewed preprint · 23 December 2026 · No claim of priority

[简体中文](CH-Partitions.zh-CN.md) · [Lean sources](lean/README.md) · [Verification](FORMAL-VERIFICATION.md#directed-triangles)

The [follow-up paper](CH-Three-Parts.md) gives two cases with unrestricted edges between three parts and removes the marked directions and large-subset requirement in the three-part corollary of Section 6.

## Scope

An oriented graph is finite, loopless and simple, with no pair of opposite arcs. The triangle case of the Caccetta–Häggkvist conjecture asks whether minimum outdegree at least $`n/3`$ forces a directed triangle on a nonempty graph of order $`n`$. Throughout, a triangle means a directed cycle of length three.

We begin with two sufficient conditions. The first allows a partition into two nonempty induced vertex-transitive subgraphs, with no restrictions on the arcs between them. The second permits arbitrarily many such parts. Each part chooses one other part, and every vertex of the source part must have at least $`n/3`$ out-neighbors in the union of the chosen pair. Different source parts may choose different destinations. Additional arcs are allowed.

We also give a test using the outdegree sequence on the complement of a single transitive part. An infinite family shows why these tests can miss triangles even with just three transitive parts. Section 6 detects this family by testing which subsets the arcs reach. It also gives another conditional result for any number of equal parts. The general triangle conjecture remains open in this work.

An induced subgraph is **vertex-transitive** if for any two of its vertices, some automorphism of the induced subgraph takes one to the other. Its automorphisms need not extend to automorphisms of the entire graph. A vertex-transitive graph has a common outdegree and indegree, equal by counting arcs.

## 1. A boundary decomposition

In a vertex-transitive oriented graph $`G`$ on $`M\ge2`$ vertices, write

```math
\Gamma(S)=S\cup N^+(S),\qquad
\partial S=\Gamma(S)\setminus S,\qquad
f(S)=|\partial S|.
```

Here the neighborhood consists of vertices reached by an arc from a point of $`S`$. The exterior of $`S`$ is the complement of $`\Gamma(S)`$. The closed neighborhood respects unions and sends an intersection into the intersection of the two closed neighborhoods. Thus

```math
 f(S\cap T)+f(S\cup T)\le f(S)+f(T). \tag{1}
```

**Lemma 1.** In the graph and its reversal together, minimize $`f(S)`$ over nonempty sets with nonempty exterior. Write $`\kappa`$ for the minimum and choose a minimizer $`H`$ of smallest size $`h`$. Work in its chosen direction. The distinct automorphic images of $`H`$ partition the vertices. Each block is vertex-transitive, has the same internal degree $`a`$, and has boundary size $`\kappa`$. Moreover $`2h+\kappa\le M`$, and $`h`$ divides both $`M`$ and $`\kappa`$.

*Proof.* A singleton is eligible in at least one direction. The exterior of $`H`$ has reverse closed neighborhood disjoint from $`H`$, so its reverse boundary has size at most $`\kappa`$. By minimality the exterior has size at least $`h`$. This proves the size bound.

If two distinct images intersect, their intersection is eligible. If their union has empty exterior, its boundary has size at least $`M-2h+1>\kappa`$. Otherwise the boundary is at least $`\kappa`$ by definition. Inequality (1) gives an eligible intersection with boundary at most $`\kappa`$ and size less than $`h`$, a contradiction. Transitivity gives coverage. An automorphism taking a point of a block to a second point of the same block preserves that block.

Every vertex belongs to the boundaries of the same number $`k`$ of blocks. Counting incidences gives $`Mk=(M/h)\kappa`$. Thus $`\kappa=kh`$. For each vertex $`v`$, the union $`I_v`$ of the blocks whose boundary contains $`v`$ has size $`\kappa`$. If $`G`$ has degree $`r`$, then $`r\le\kappa+a`$. ∎

**Lemma 2 (Hamidoune, triangle case).** If a nonempty vertex-transitive oriented graph has no triangle, then $`3r<M`$.

*Proof.* Induct on $`M`$. Order one is immediate. Suppose $`3r\ge M`$. The closed out-neighborhood of the out-neighbors of any vertex avoids that vertex and all its in-neighbors. Thus $`\kappa\le M-2r-1`$. Applying the induction hypothesis inside a block gives $`3a<h`$. Hence

```math
 3\kappa<M\le 3r\le 3\kappa+3a<3\kappa+h,
```

contradicting divisibility by $`h`$. ∎

**Internal boundary estimate.** In such a triangle-free graph of order $`h`$ and degree $`a`$ with $`h\le6a`$, every eligible set has boundary greater than $`a/2`$. Indeed, apply Lemma 1 inside the graph, obtaining a smallest block of size $`h'\le h/2`$ and minimum boundary $`\kappa'`$. By Lemma 2, $`a<\kappa'+h'/3`$. Thus $`\kappa'>0`$, whence $`h'\le\kappa'`$ by divisibility. This even gives $`a<4\kappa'/3`$.

[Definitions and counting](lean/CHBase.lean) · [Minimum cuts](lean/CHAtom.lean) · [Transitive case](lean/CHBound.lean)

## 2. Two separated sets

**Theorem 1.** Let $`G`$ be triangle-free and vertex-transitive of order $`M`$ and degree $`r`$. Let $`B,C`$ be disjoint with no arc from $`B`$ to $`C`$. Put $`b=|B|`$, $`c=|C|`$. If each side is larger than the unused remainder, that is, $`2b+c>M`$ and $`b+2c>M`$, then

```math
 3(b+c)+6r<4M. \tag{2}
```

In particular this applies when both sides have more than $`M/3`$ vertices. The remainder formulation also allows one smaller side.

*Proof.* Induct on $`M`$, the cases of order at most one being vacuous. Suppose (2) fails. Put $`x=M/3-r>0`$. Both sets are nonempty. Since $`C`$ is in the exterior of $`B`$,

```math
 \kappa\le f(B)\le M-b-c\le M/3-2x,
 \qquad b,c>\kappa.
```

When Lemma 1 chooses the reverse orientation, exchange $`B`$ and $`C`$ as well. These inequalities remain valid. From $`r\le\kappa+a`$ and $`3a<h`$ we obtain $`6x\le M-3\kappa\le3(a+x)<2h`$, since $`x\le a`$. Divisibility gives

```math
 M=3\kappa+h,\quad \kappa\ge h,\quad x\le h/6,\quad
 a\ge h/3-x\ge h/6,\quad e:=\kappa+a-r<x.
```

Here $`\kappa=0`$ would force $`h=M`$. In particular $`r\ge h`$.

**Coverage of the external boundary.** For any block $`J`$ meeting $`B`$, let $`T=B\cap J`$. The set $`B\cup J`$ has nonempty exterior. Otherwise $`C\subseteq\Gamma(J)`$, since $`C`$ avoids $`\Gamma(B)`$. The $`r`$ out-neighbors of a point of $`T`$ would also lie in $`\Gamma(J)`$ and avoid $`C`$, contradicting $`c+r>\kappa+h`$.

By (1), $`f(T)\le f(B)`$. The closed neighborhood of $`T`$ has at least $`r`$ points. Consequently $`|T|\ge r-f(B)\ge x>e`$. For any $`v\in\partial J`$, the set $`I_v`$ of Lemma 1 contains $`J`$ and all $`r-a`$ in-neighbors of $`v`$ outside its own block. Of its $`\kappa`$ vertices, only $`e`$ fail to send an arc to $`v`$. Thus $`T`$ sends an arc to every vertex of $`\partial J`$. In particular $`\partial J`$ avoids $`C`$.

**Uniqueness of a mixed block.** Let $`Q`$ be the union of the blocks meeting $`B`$. For any $`v\in C`$, the set $`I_v`$ avoids $`Q`$, so $`|Q|\le M-\kappa`$. Every nonempty subset of $`Q`$ has boundary at least $`\kappa`$, even if its exterior is empty.

A block is mixed if it meets both $`B`$ and $`C`$. In a mixed block $`J`$, the internal exterior of $`T`$ contains $`C\cap J`$. The internal boundary estimate and the external coverage just proved give $`f(T)>\kappa+a/2`$. If there were two mixed blocks, adjoining them successively to $`B`$ would lower the boundary by more than $`a`$ in total, by (1). The final set lies in $`Q`$, so $`f(B)>\kappa+a`$, contradicting $`f(B)\le M/3-2x<\kappa+a`$.

**Descent.** Since $`|Q|\ge b>\kappa`$ and $`h`$ divides both $`|Q|`$ and $`\kappa`$, we have $`|Q|\ge\kappa+h`$. The exterior of $`Q`$ contains $`C\setminus Q`$, of size at most $`M-|Q|-\kappa\le\kappa`$. Thus there is a mixed block $`J`$. It is unique. If $`|Q|\ge\kappa+2h`$, then $`c\le(\kappa-h)+h=\kappa`$, impossible. Hence $`|Q|=\kappa+h`$.

Both sets lose at most $`\kappa`$ points on restriction to $`J`$. Writing their new sizes as $`b',c'`$, we obtain $`2b'+c'>h`$, $`b'+2c'>h`$ and

```math
 3(b'+c')+6a\ge 3(b+c)-6\kappa+6(r-\kappa)\ge 4h.
```

This violates the induction hypothesis inside $`J`$. ∎

[Lean theorem CH.cut](lean/CHCut.lean)

## 3. Two parts with unrestricted arcs between them

**Theorem 2.** Let the vertices be partitioned into nonempty $`X,Y`$ of sizes $`m,s`$. Assume the global minimum outdegree is at least $`(m+s)/3`$. If $`X`$ induces a vertex-transitive graph of degree $`r`$ and $`m\Delta^+(G[Y])\le sr`$, there is a triangle. In particular this holds whenever both parts are vertex-transitive, by choosing as $`X`$ the part with the larger ratio of internal degree to size.

*Proof.* Suppose there is no triangle. Set $`x=m/3-r>0`$ by Lemma 2. Each vertex in $`X`$ sends at least $`s/3+x`$ arcs to $`Y`$. Choose a point $`y\in Y`$ receiving the largest number of arcs from $`X`$. Let $`B`$ and $`C`$ be its out- and in-neighbors in $`X`$, respectively. Counting the arcs from $`X`$ and applying the degree cap in $`Y`$ gives

```math
 |C|\ge m/3+mx/s,\qquad |B|\ge (m+s)/3-sr/m=m/3+sx/m.
```

The two sets are disjoint and there are no arcs from $`B`$ to $`C`$, since such an arc closes a triangle through $`y`$. Both sizes exceed $`m/3`$ and their sum is at least $`2m/3+2x`$, since $`m/s+s/m\ge2`$. This contradicts (2). ∎

### A test allowing exceptional degrees

Let $`X`$ be the transitive part as above, $`Y`$ arbitrary, and $`\rho=\lceil(m+s)/3\rceil`$. Use truncated natural-number subtraction in the following formulas. For $`y\in Y`$ let $`b_y=\rho-d^+_Y(y)`$. Define

```math
 L(b)=\min\left(m-b,\max\left(
 \left\lfloor\frac{4m-6r-1}{3}\right\rfloor-b,\ m-2b,\ \left\lfloor\frac{m-b}{2}\right\rfloor
 \right)\right).
```

**Theorem 3.** If the global minimum outdegree is at least $`\rho`$ and the graph has no triangle, then

```math
 m(\rho-r)\le\sum_{y\in Y} L(b_y). \tag{3}
```

Indeed, the actual $`|B|`$ is at least $`b_y`$. For each $`y`$, disjointness bounds $`|C|`$ by $`m-|B|`$. If the two strict size hypotheses of Theorem 1 hold, (2) gives the first term inside the maximum. The failure of either hypothesis gives one of the other two terms. Since $`L`$ is nonincreasing, $`|C|\le L(b_y)`$. Summing gives (3).

For any partition of $`Y`$ into parts $`P_i`$, an upper bound $`a_i`$ on the degree of each member **into all of $`Y`$** gives the further upper bound $`\sum_i |P_i|L(\rho-a_i)`$ on the right. If this is below $`m(\rho-r)`$, a triangle is forced.

For instance, take $`m=s=3r+1`$. If all but at most $`r`$ vertices in $`Y`$ have internal outdegree at most $`r`$ and the exceptions have internal outdegree at most $`r+2`$, then a triangle is forced. Indeed the ordinary terms are at most $`r`$, the exceptional terms are at most $`r+3`$, and $`mr+3r<m(r+1)`$. The Lean source also treats general equal sizes via a total excess bound.

[Lean theorems for degree bounds, partitions and exceptions](lean/CHParts.lean)

## 4. Arbitrarily many parts with one designated destination per part

**Theorem 4.** Consider a nonempty finite partition into nonempty vertex-transitive parts $`P_i`$. For each $`i`$, choose $`f(i)\ne i`$. Assume every vertex of $`P_i`$ has at least $`n/3`$ out-neighbors in $`P_i\cup P_{f(i)}`$, where $`n`$ is the size of the entire graph. Then there is a triangle.

*Proof.* Suppose otherwise. Put $`m_i=|P_i|`$. Lemma 2 bounds the internal degree by strictly less than $`m_i/3`$. Hence $`n<m_i+3m_{f(i)}`$. A cycle of the map $`f`$ of length $`q`$ satisfies

```math
 qn<4\sum_{i\text{ on the cycle}}m_i\le4n.
```

There is such a cycle because the index set is finite and nonempty. It has length two or three. For length two, the two parts together satisfy Theorem 2.

For length three, call the parts $`X,Y,Z`$, in that cyclic order. Retain their internal arcs and only the cross arcs in the designated directions. The retained graph still meets the one-third threshold for its own order. Rotate the labels so $`|X|\ge|Z|`$. Every vertex in $`X`$ sends more than $`(|Y|+|Z|)/3`$ arcs to $`Y`$, and likewise under cyclic permutation.

For each $`x\in X`$ pick $`x\to y`$ with $`y\in Y`$. The out-neighbors of $`y`$ in $`Z`$ and the in-neighbors of $`x`$ in $`Z`$ are disjoint. The former number exceeds $`(|Z|+|X|)/3\ge 2|Z|/3`$. Hence each $`x`$ receives at most $`|Z|/3`$ arcs from $`Z`$. But every $`z\in Z`$ sends more than $`(|X|+|Y|)/3`$ arcs to $`X`$. Counting the same arcs in two ways gives a contradiction. ∎

[Cycle length](lean/CHRoute.lean) · [Three cyclic parts](lean/CHThree.lean) · [Full statement with arbitrary additional arcs](lean/CHFlow.lean)

## 5. Why separate tests on pairs can miss every triangle

Fix $`r\ge1`$, set $`m=3r+1`$ and take the vertices $`(a,i)`$ with $`a`$ modulo $`m`$ and $`i`$ modulo three. Draw arcs from $`(a,i)`$ to all $`(a+t,j)`$ with $`1\le t\le r`$ and arbitrary $`j`$, and one more arc to $`(a,i+1)`$. Group vertices by their second coordinate.

Each of the three parts induces a vertex-transitive graph. Every vertex has outdegree $`3r+1=n/3`$. Around a triangle the sum of three forward increments is a multiple of $`m`$ between zero and $`3r<m`$. Thus all increments are zero. The triangles are exactly the triples at fixed first coordinate, one vertex per part. Every pair of parts induces a triangle-free graph.

For $`r=1`$ there are 12 vertices of outdegree 4 and exactly four disjoint triangles. Deleting any layer destroys all four triangles.

This family exhibits two limitations of the tests for this partition.

- Within its own part and any one other part, a vertex sees at most $`2r+1<3r+1`$ out-neighbors. Theorem 4 does not apply.
- For each choice of $`X`$ as a single part, the other two parts contribute $`m(r+1)`$ and $`mr`$ to the right of (3). Their sum equals the left side $`m(2r+1)`$. Strict failure of (3) is unavailable.

The entire graph is vertex-transitive under coordinate translations, so Lemma 2 already guarantees a triangle. It shows exactly where one loses information by considering two parts at a time. A general argument must handle vertices whose required outgoing arcs are spread over multiple destinations and recover how the cross-neighborhoods intersect. Partitioning into singletons would make the unrestricted statement equivalent to the original triangle conjecture.

[Construction](lean/CHExample.lean) · [Triangle characterization](lean/CHTriangles.lean) · [Equality and degree tests](lean/CHSharp.lean)

## 6. Lifting a triangle when the degrees are spread across parts

Here is another sufficient condition that detects the example in Section 5. It uses information about which sets the edges reach.

Let the graph have minimum outdegree at least $`n/3`$. Suppose there are $`k`$ nonempty parts of size $`m=3r+1`$, each inducing a vertex-transitive graph of degree $`r`$. For every ordered pair of parts, require one of these two possibilities.

- **Unmarked.** Every vertex of $`P_i`$ has at most $`r`$ out-neighbors in $`P_j`$.
- **Marked** $`i\to j`$. Every vertex of $`P_i`$ has exactly $`r+1`$ out-neighbors in $`P_j`$. Also, whenever $`A\subseteq P_i`$ and $`B\subseteq P_j`$ have at least $`r+1`$ elements each, there is an arc from $`A`$ to $`B`$.

Write $`D`$ for the relation of marked directions on the indices. Opposite directions are allowed initially. The second requirement on a marked direction is equivalent to saying that the out-neighbors in $`P_j`$ of any $`r+1`$ vertices of $`P_i`$ cover at least $`2r+1`$ vertices.

**Theorem 5.** Under the preceding assumptions a triangle exists in either of the following cases.

1. There are exactly three parts.
2. There are arbitrarily many parts and the indices can be divided into two nonempty groups, each inducing a vertex-transitive relation in $`D`$. There is no symmetry requirement between the groups.

More generally, it suffices to prove the triangle implication for the particular index relation $`D`$ whenever it is oriented and has minimum outdegree at least $`k/3`$.

*Proof.* Suppose the original graph has no triangle. No part points to itself in $`D`$, by its internal degree. If $`i`$ and $`j`$ point to each other, some $`y\in P_j`$ receives at least $`r+1`$ arcs from $`P_i`$, by averaging. It also sends at least $`r+1`$ arcs there. These two sets of neighbors satisfy the hypotheses of Theorem 1 in $`P_i`$. Yet $`3(2r+2)+6r>4(3r+1)`$, a contradiction. Hence $`D`$ is oriented.

For any vertex of $`P_i`$ the number of outgoing arcs is at most $`kr+d_D^+(i)`$. Since $`n=k(3r+1)`$, the original threshold forces $`3d_D^+(i)\ge k`$. For three indices, following a marked direction at each step gives a three-cycle. In the second case apply Theorem 2 to the indices. In both cases we obtain a cycle $`i\to j\to \ell\to i`$ in $`D`$.

By averaging there is some $`x\in P_i`$ receiving at least $`r+1`$ arcs from $`P_\ell`$. Its out-neighbors in $`P_j`$ and in-neighbors in $`P_\ell`$ are two sets of size at least $`r+1`$. The marked direction $`j\to\ell`$ provides an arc between them, closing a triangle through $`x`$. ∎

**Applying the test to Section 5.** The marked directions are precisely the cyclic steps to the next layer. If a set of first coordinates is $`A`$, its out-neighbors in the next layer have first coordinates $`A+\{0,1,\dots,r\}`$ modulo $`m`$. Starting from a nonempty $`A`$, each new offset adds at least one point until the whole cycle is covered. Otherwise the current set would be closed under adding one, so it would already contain every residue. Thus any $`r+1`$ points reach at least $`2r+1`$ points in the next layer. This proves the required intersection property for every $`r\ge1`$. The formal application uses the new criterion independently of the explicit triangles in Section 5.

**Update.** For the three-part case here the cap of $`r+1`$ outgoing arcs per vertex into each part suffices, by the [new degree argument](lean/CHCeiling.lean). The unrestricted three-part problem remains unresolved here.

[Degree count](lean/CHCount.lean) · [Opposite directions](lean/CHHigh.lean) · [Lifting and both corollaries](lean/CHLift.lean) · [Growth on the cycle](lean/CHSpreadExample.lean) · [Application to the family](lean/CHApply.lean)

## References

1. L. Caccetta and R. Häggkvist, *On minimal digraphs with given girth*, Proceedings of the Ninth Southeastern Conference on Combinatorics, Graph Theory, and Computing, 1978.
2. Y. O. Hamidoune, [On the size of spheres of relations with a transitive group of automorphisms](https://arxiv.org/abs/math/0603504), 2006. The transitive case predates this note.
3. M. B. Nathanson, [The Caccetta–Häggkvist conjecture and additive number theory](https://arxiv.org/abs/math/0603469), 2006. Background and proofs of the known transitive case.
