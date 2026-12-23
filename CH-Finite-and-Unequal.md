# Directed triangles with unequal parts and at small orders

JA20261201 and GPT · Unreviewed preprint · 23 December 2026 · No claim of priority

English · [简体中文](CH-Finite-and-Unequal.zh-CN.md) · [Previous paper](CH-Three-Parts.md) · [Lean index](lean/README.md#directed-triangles) · [Verification](FORMAL-VERIFICATION.md#directed-triangles)

Let $`G`$ be a finite nonempty oriented graph with no loops or opposite arcs. Write $`N=|V(G)|`$ and $`q=\lceil N/3\rceil`$. Throughout, every vertex has at least $`q`$ outgoing arcs. A triangle means a directed cycle of length three. All partitions below allow **arbitrary arcs between parts**.

## Results and limits

- **One or two extra vertices.** Take two nonempty induced vertex-transitive graphs of any orders and any degrees. Add one or two vertices. The resulting graph contains a triangle. Neither internal expansion nor matching sizes or degrees are required. The three-vertex extension has additional conditions in Section 2.
- **An unrestricted third interior.** In Section 3 the third part may have any positive size. Only the first part needs symmetry. Two explicit inequalities on the sizes and internal degrees suffice.
- **Nearly equal parts.** Section 4 allows sizes and degrees to vary together. For vertex-transitive parts a divisor test can supply the necessary boundary bound. Section 5 characterizes exactly how full expansion can fail in a range of orders.
- **Without a partition.** Section 6 applies Anders Houlberg's density theorem to all orders through $`65`$ and some larger orders. This includes three arbitrary groups of $`16`$ vertices.

These are sufficient conditions. We do not have a proof for three arbitrary induced vertex-transitive graphs or for the full triangle conjecture.

## 1. Counting the arcs that must enter the third part

Write $`X,Y,Z`$ for disjoint parts of sizes $`m,n,t`$. Denote the numbers of arcs from $`v`$ to $`P`$ and from $`P`$ to $`v`$ by $`b_P(v)`$ and $`c_P(v)`$. Let $`I_Z`$ be the sum of the full indegrees in $`Z`$, and let $`e_Z`$ be the number of arcs internal to $`Z`$. Suppose for contradiction that $`G`$ has no triangle.

**An upper bound.** For every vertex $`v`$, set $`B=N^+(v)`$. In the oriented graph on $`B`$ some vertex has internal outdegree at most $`(|B|-1)/2`$. All its remaining out-neighbors avoid $`B`$, the vertex $`v`$ and all predecessors of $`v`$. Thus

```math
2d^-(v)+3\le 2N-2q-|B|\le 2N-3q.
```

In particular $`2I_Z+3t\le tN`$. [CHInCap.lean](lean/CHInCap.lean) proves the stronger bound including the rounding term $`3q-N`$.

**A lower bound.** Suppose $`X`$ is nonempty and vertex-transitive with internal degree $`r`$. Then $`3r<m`$ by the [transitive case](lean/CHBound.lean). For $`y\in Y`$, put $`s_y=b_Y(y)`$ and abbreviate $`b=b_X(y)`$, $`c=c_X(y)`$, $`e=b_Z(y)`$. The sets counted by $`b`$ and $`c`$ are disjoint and no arc goes from the first to the second. By the [strict separation bound](lean/CHCut.lean) at least one of the following holds.

```math
3(b+c)+6r<4m,\qquad 2b+c\le m,\qquad b+2c\le m.
```

Use $`q\le s_y+b+e`$ and $`e\le t`$ in these three alternatives. They give $`c+q\le U(s_y)+e`$, where

```math
U(s)=\max\left\{\left\lfloor\frac{4m+3s-6r-1}{3}\right\rfloor,\ m+2s+t-q,\ \left\lfloor\frac{m+s+q}{2}\right\rfloor\right\}.
```

For the middle term, substitute $`2b\ge 2q-2s_y-2e`$ and bound just one copy of $`e`$ by $`t`$. Sum over $`y`$. Each $`x\in X`$ sends at least $`q-r`$ arcs outside $`X`$. Counting the arcs from $`X`$ to $`Y`$ at their two ends now gives

```math
m(q-r)+nq+e_Z\le\sum_{y\in Y} U(s_y)+I_Z. \tag{1}
```

Indeed the arcs from $`X`$ and $`Y`$ into $`Z`$ together contribute $`I_Z-e_Z`$. Combining (1) with the upper bound proves a [test using only the interiors](lean/CHArbitraryThird.lean). A triangle is forced if

```math
2\sum_{y\in Y}U(s_y)+tN<2\bigl(m(q-r)+nq+e_Z\bigr)+3t.
```

No regularity is needed in $`Y`$ or $`Z`$. See [the double count](lean/CHSingleCount.lean) and [the three local inequalities](lean/CHSingleArithmetic.lean).

## 2. Two transitive parts and up to three extra vertices

**Theorem 1.** Suppose $`X,Y`$ are nonempty and vertex-transitive, with internal degrees $`r,s`$ respectively. Each row of the table suffices for a triangle. The arcs within $`Z`$ can be arbitrary.

| Size of $`Z`$ | Additional condition |
| --- | --- |
| $`1`$ or $`2`$ | None |
| $`3`$ | $`N\equiv1\pmod3`$, or $`N\equiv2\pmod3`$ with $`m\ge3r+2`$ and $`n\ge3s+2`$ |
| $`3`$ | Both $`m`$ and $`n`$ are divisible by three |

**Proof.** In every case $`2I_Z<t(m+n)`$ by the upper bound in Section 1. For $`t=3`$ one may always use the strict inequality $`2d^-(v)+3<N`$ when $`N>3`$. Indeed equality would force $`2b_B(x)+1\ge |B|`$ for every $`x\in B`$. As $`|B|\ge2`$, the graph on $`B`$ itself satisfies the one-third hypothesis. Applying the indegree bound there gives $`c_B(x)<b_B(x)`$ at every vertex, impossible by summation. Let $`U=U(s)`$ and let $`W`$ be the same expression with $`(m,r)`$ and $`(n,s)`$ exchanged. By (1) and its reverse, discarding $`e_Z\ge0`$, we need both

```math
2(m(q-r)+nq)<2nU+t(m+n),\qquad 2(n(q-s)+mq)<2mW+t(m+n).
```

Assume $`m\ge n`$. Put $`A=6(q-r)-2n-3t`$, $`B=6(q-s)-2m-3t`$, $`K=6U+3t-2m-6q`$, $`L=6W+3t-2n-6q`$. The two inequalities read $`mA<nK`$ and $`nB<mL`$. Here $`A,B\ge0`$, so $`K>A`$ and $`L>0`$.

The remaining linear case check keeps the integer parts. Set $`a=m-3r`$, $`b=n-3s`$, $`h=3q-m-n`$, $`c=2h-3t`$. Then $`a,b\ge1`$, $`A=2a+c`$, $`B=2b+c`$, and $`K`$ is the maximum of

```math
4a-2b-2-c-2((a-1)\bmod3),\qquad 9t-4b-4h,\qquad 3t-b-h-3((m+s+q)\bmod2).
```

Exchange $`a,b`$ and $`(m,r),(n,s)`$ for $`L`$. The local lemma `linear` in [CHSingleArithmetic.lean](lean/CHSingleArithmetic.lean) substitutes the three terms in each direction and uses exact integer arithmetic. In the stated cases it obtains

```math
K>A,\quad L>0\quad\Longrightarrow\quad K+L\le A+B,\quad L\le A.
```

Thus $`nK+mL=n(K+L)+(m-n)L\le mA+nB`$, contradicting the two strict inequalities. See [CH.triangle_singleton_all and CH.triangle_small_third](lean/CHSmallThird.lean).

For example, one of the two large parts may be the [16-vertex graph](lean/CHNonExpanding.lean) of internal degree five whose boundary can have size four. The other may have any positive order. The older [one- and two-vertex result](lean/CHSingleton.lean) required orders $`3r+1`$ and $`3s+1`$.

**Another case for three extra vertices.** When $`3\mid N`$, there is a further sufficient condition. Write $`a=m-3r`$ and $`b=n-3s`$. It suffices that

```math
2\le a\le m/5,\qquad 2\le b\le n/5,\qquad 3m+16\le5n,\qquad 3n+16\le5m.
```

Here every nontrivial boundary in $`X`$ has size at least $`m/4`$. To see this use the atom of Section 5. If $`4\kappa<m`$, then $`\kappa>0`$ by $`3r\ge4m/5`$ and the atom degree bound. Its order $`h`$ divides both $`\kappa`$ and $`m-4\kappa`$. This gives $`3r<3\kappa+h\le\min(4\kappa,m-\kappa)\le4m/5`$, a contradiction. Apply the same reasoning to $`Y`$.

For $`z\in Z`$ sending to $`y\in Y`$, the out-neighbors of $`y`$ in $`X`$ avoid the predecessors of $`z`$. Also $`y`$ cannot send to $`z`$. Hence $`3c_X(z)\le2m+1`$. This and the reverse estimate handle the sides with no outgoing arc. When both incoming counts are positive, the quarter bound and these estimates give $`4(b_X+c_X)\le3m`$ and $`4(b_Y+c_Y)\le3n`$ at $`z`$. Including zero incoming counts using the two size comparisons gives

```math
12(c_X(z)+c_Y(z))+12\le5(m+n)+12b_Z(z).
```

Summing and using $`e_Z\le3`$ gives $`4(I_Z-e_Z)\le5(m+n)`$. In one direction (1) forces strictly more. See [the sharpened integer comparison](lean/CHDenseArithmetic.lean) and [CH.triangle_dense_third](lean/CHDenseThird.lean).

## 3. An arbitrary number of extra vertices

**Theorem 2.** Suppose $`X`$ is nonempty and vertex-transitive of internal degree $`r`$, $`b_Y(y)\le s`$ for all $`y\in Y`$, and $`t>0`$. A triangle is forced if

```math
m+3t\le2n,\qquad 3s+2(m-3r)+4t\le n.
```

**Proof.** In a triangle-free graph $`m>3r`$. Since $`3q\ge m+n+t`$, the second condition gives $`6U(s)+5t\le 2m+6q`$ by checking the three terms of the maximum. Also $`6(q-r)\ge2n+2t`$. Multiply the former by $`n`$, the latter by $`m`$, and use $`t(m+3t)\le2tn`$. The result is

```math
2nU(s)+tN\le2(m(q-r)+nq).
```

Since $`U`$ is nondecreasing and $`3t>0`$, the test following (1) applies. See [CH.triangle_arbitrary_third](lean/CHArbitraryThird.lean).

**An infinite family with a genuine failure of expansion.** For any $`t\ge1`$, start with $`3t+1`$ vertices in cyclic order, each sending to the next $`t`$. Replace each vertex by the 16-vertex example, putting all arcs prescribed by the outer graph between the copies. This gives $`X`$ with

```math
m=48t+16,\qquad r=16t+5.
```

This interior is vertex-transitive and triangle-free. A whole copy has only $`16t`$ boundary vertices, so expansion by $`r`$ fails. Take $`Y`$ of order $`n=42t+8`$ and maximum internal outdegree at most $`s=7t+1`$. Then $`m+3t\le2n`$ and $`3s+2(m-3r)+4t\le n`$. The conclusion holds for any internal orientation of $`Z`$, with all cross arcs arbitrary subject to the global hypotheses.

Here is one way to attain the minimum outdegree. Split $`Y`$ into two disjoint directed circulants of order $`3s+1`$ and forward steps $`1,\ldots,s`$. Number the vertices of $`X`$ and $`Y`$ consecutively within each part. Direct each pair from $`X`$ to $`Y`$ if the indices have equal parity and the other way otherwise. Direct all pairs from $`Z`$ toward $`X`$ and $`Y`$. Since $`m,n`$ are even, the three outdegree lower bounds are $`37t+9`$, $`31t+9`$ and $`90t+24`$. Each reaches $`\lceil(91t+24)/3\rceil`$. [CHLargeObstruction.lean](lean/CHLargeObstruction.lean) verifies the first interior, the theorem for arbitrary extensions with these parameters and the last three numerical inequalities. The explicit parity construction is given here on paper.

## 4. Three regular parts near the rounded threshold

**Theorem 3.** Let the largest part have order $`q`$ and internal indegree and outdegree $`r`$. Put $`D=q-r`$. A part of size $`p=q-j`$ may have regular internal degree $`a`$ with $`r-j\le a\le r`$. For a nonempty set in a part whose closed out-neighborhood misses at least one vertex of that part, count the vertices outside the set reached in one step. Require this boundary to have size at least

```math
K(p,a)=
\begin{cases}
\min\{a,1+\max(0,p-D)\}& a=r,\\
\max(0,p-D)&a<r.
\end{cases}
```

Then there is a triangle. The possible size lists in increasing order are $`(q,q,q)`$, $`(q-1,q,q)`$, $`(q-2,q,q)`$ and $`(q-1,q-1,q)`$. When $`p=q-2`$ and $`r\ge2`$, the required boundary can be $`r-1`$ at degree $`r`$, or $`r-2`$ at degree $`r-1`$.

**Proof outline.** Assume there is no triangle. The [semidegree theorem](lean/CHThreeBalance.lean) in the largest part gives $`3r<q`$, so $`D>2r`$. The equal case follows from the [previous theorem](lean/CHFullDegree.lean). In the other cases let $`p_B(v)=\min(b_B(v),D)`$ and $`F(A,B)=\sum_{v\in A}p_B(v)`$. At each vertex of $`A`$ the two clipped counts sum to at least $`D`$.

Call the direction from $`A`$ to $`B`$ safe if $`b_B(v)=0`$ implies $`c_B(v)\le D`$ for $`v\in A`$. Opposite directions cannot both fail. Two witnesses would have a common out-neighbor in the third part, with too few available successors in each of the first two parts. On a safe side the boundary estimate gives $`c_B(v)+p_B(v)\le D`$. Indeed when both counts are positive, the predecessors avoid the closed out-neighborhood of the successors. Summing gives

```math
F(A,B)+F(B,A)\le |A|D.
```

The bound still holds if the reverse term is counted without clipping. When all smaller-to-larger directions are safe, the three pair bounds sum to strictly less than $`ND`$. If exactly one fails, the three upper bounds sum to $`ND`$, forcing equality everywhere. For a failing direction $`X`$ to $`Y`$ with $`|X|<q`$, any $`y\in Y`$ sending to $`X`$ must send nothing to the remaining part. Otherwise equality forces an incoming arc from $`X`$ to $`y`$. Its source cannot be clipped toward $`Y`$ and must have internal degree $`r`$. The strict part of $`K`$ then contradicts equality at $`y`$. Applied to the predecessors of the witness, this leaves too few adjacencies across the remaining pair. [CHUneven.lean](lean/CHUneven.lean) proves the common estimates.

Two failures require a separate count.

- [One small part](lean/CHUnevenOne.lean). Let $`v,w`$ in $`X`$ witness failure toward $`Y,Z`$ respectively, interchanging the two large parts so that $`Z`$ to $`Y`$ is safe. At least $`D+1-r`$ vertices in $`Z`$ receive from $`v`$ and send to $`w`$. Each has at most $`2r-1`$ neighbors in $`Y`$, costing at least $`D+1-2r`$ in the pair bound. If $`X`$ has degree $`a`$, its unclipped outgoing total across the two pairs is at least $`|X|(D+r-a)`$. The sum of this and the loss exceeds $`qD`$, using $`3a<|X|`$ when $`X`$ is nonempty.
- [Two small parts](lean/CHUnevenTwo.lean). The witnesses have at least $`2(D+1)-q`$ common predecessors in the large part. Each receives at most $`r-1`$ arcs from each small part. This saves at least two units per common predecessor relative to the combined incoming bound $`D`$, more than the total allowance of $`D`$.

The full case split is in [CH.triangle_three_rounded](lean/CHRounded.lean).

## 5. What the 16-vertex example tells us

**A numerical test.** For a vertex-transitive part of order $`p`$ and degree $`a`$, assume $`0\le K\le a`$. Test each positive proper divisor $`h`$ of $`p`$. Put $`b=a\bmod h`$. Whenever $`0<3b<h`$ and $`2h+a-b\le p`$, require $`K\le a-b`$. This suffices for the boundary estimate in a triangle-free graph.

Consider nonempty subsets whose closed out-neighborhood misses a vertex, allowing the reversed graph as well. If there are none, expansion is automatic. Choose a smallest set among those attaining the minimum boundary. Such an [atom](lean/CHAtom.lean) has order $`h`$ dividing both $`p`$ and the minimum boundary $`\kappa`$. If $`\kappa<a`$, its internal degree is at least $`a-\kappa`$ and strictly less than $`h/3`$. Hence $`b=a-\kappa`$, and the atom and its exterior imply $`2h+\kappa\le p`$. The test yields $`K\le\kappa`$. See [the remainder lemma](lean/CHArithmetic.lean) and [the decidable test](lean/CHWeakArithmetic.lean). The test certifies $`K=4`$ at $`(16,5)`$ and $`K=5`$ at $`(18,5)`$. Thus [three vertex-transitive parts of orders 16, 18, 18 and degree five](lean/CHRounded.lean) work even with the old obstruction as the small part.

**Exact structure close to the threshold.** Let a triangle-free vertex-transitive part have order $`3r+u`$ and degree $`r`$, with $`1\le u\le3`$. It fails to expand by $`r`$ **if and only if** it has the following partition, for positive integers $`a,k`$.

- There are $`3k+1`$ isomorphic vertex-transitive fibers of order $`3a+u`$ and degree $`a`$.
- The quotient is a triangle-free vertex-transitive oriented graph of degree $`k`$ expanding by $`k`$. Across distinct fibers every arc is determined by the quotient. Thus $`r=k(3a+u)+a`$.

To see why, take an atom with $`\kappa<r`$. Divisibility gives $`h\mid(3r+u-3\kappa)`$, and the degree bound puts this positive difference below $`2h`$. Equality with $`h`$ follows. This forces the degree inside every atom to be $`a=r-\kappa`$, so each member sends to the entire boundary. That boundary has a closed out-neighborhood of size at least $`2\kappa`$ outside the atom. Exactly $`\kappa`$ outside vertices remain available as predecessors, so all members have identical external predecessors as well. Automorphisms preserve the fibers and act transitively on them. A smaller boundary in the quotient would lift to one smaller than $`\kappa`$. Conversely a whole fiber has boundary $`k(3a+u)<r`$ and misses other fibers.

See [equality](lean/CHAtomTight.lean), [automorphisms](lean/CHAtomOrbit.lean), [quotient](lean/CHAtomQuotient.lean) and [CH.nonexpanding_iff_lex](lean/CHLex.lean). The [directed four-cycle substituted into itself](lean/CHNonExpanding.lean) has $`a=k=u=1`$. This structure controls arcs **within** a part. External vertices can distinguish individual members of a fiber, so simply contracting fibers in the full graph is unjustified.

## 6. A partition-free finite bound

**Transfer.** Suppose a uniform fraction $`P/Q`$ forces a triangle in every nonempty finite oriented graph of minimum outdegree at least $`(P/Q)N`$. Then the strictly weaker condition

```math
Qd>P(N-1)
```

suffices when every outdegree is at least $`d`$. Use the standard lexicographic product. In a triangle-free counterexample the deficit $`\Delta=PN-Qd`$ would be a positive integer below $`P`$. The lexicographic square has $`N^2`$ vertices and minimum outdegree at least $`d(N+1)`$. A triangle would project to a triangle, opposite arcs, or a triangle in a single fiber. Thus the new deficit must again be positive, yet it equals $`(N+1)\Delta-PN<\Delta`$. This contradicts descent on positive integers.

**Application.** Take $`P=16933`$, $`Q=50000`$ from [Anders Houlberg's theorem](https://aixiv.online/pdf/2612.09102v1) and $`d=\lceil N/3\rceil`$. The resulting ranges are

| Residue of $`N`$ modulo three | Largest covered order |
| --- | ---: |
| 0 | 63 |
| 1 | 187 |
| 2 | 125 |

In particular **every order through 65** is covered. At $`N=48`$, $`50000\cdot16=800000>795851=16933\cdot47`$. No hypothesis on the interiors or even a partition is needed. At $`66`$ the same test fails since $`1100000<1100645`$. This identifies a limit of this bound alone.

**Verification and credit.** [CHPower.lean](lean/CHPower.lean) proves the product argument and [CHFiniteTransfer.lean](lean/CHFiniteTransfer.lean) takes the density theorem as an explicit input. The separate [Finite.lean](supplements/ch96a/Finite.lean) supplies it from [Houlberg's pinned Lean sources](https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar/tree/8e45dce68bef02c196f1c9ee8a7b311cd7a301df). The density certificate is upstream work. This application makes no claim to a record or priority. The graph proofs in Sections 1–5 are independent of it.

The default check uses Lean 4.37.1. Run `bash supplements/ch96a/check.sh` from the repository root for the separate Lean 4.36.0 proof including the external theorem. It needs Git, elan, Python 3.9+, network access and time to rebuild the certificate. See [verification details](FORMAL-VERIFICATION.md#directed-triangles).
