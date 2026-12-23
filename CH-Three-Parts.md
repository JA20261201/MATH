# Directed triangles in three parts with arbitrary edges between parts

JA20261201 and GPT · Unreviewed preprint · 23 December 2026 · No claim of priority

English · [简体中文](CH-Three-Parts.zh-CN.md) · [Earlier paper](CH-Partitions.md) · [Lean index](lean/README.md#directed-triangles) · [Verification](FORMAL-VERIFICATION.md#directed-triangles)

## What is proved

Let $`G`$ be a finite nonempty oriented graph, with no loops or opposite arcs. Write $`n=|V(G)|`$ and suppose every vertex has outdegree at least $`\lceil n/3\rceil`$. A triangle is a directed cycle of length three. We prove two results with **no conditions on the edges between parts**.

- **Theorem A.** Split the vertices into three parts of the same size $`m`$. In each part let every internal indegree and outdegree equal $`r`$, and assume the internal expansion property below. If $`4r\le m+2`$, then $`G`$ contains a triangle. Expansion is automatic when $`m`$ is prime and each part induces a vertex-transitive graph.
- **Theorem B.** Two induced vertex-transitive parts of sizes $`3r+1`$ and $`3s+1`$ and internal degrees $`r`$ and $`s`$ may be augmented by one or two arbitrary vertices. A triangle must exist. Even the edge between the two additional vertices is optional and may point either way.

Section 4 separately treats denser parts with constraints on degrees into individual parts. It removes the marked directions and the requirement on pairs of large subsets from the three-part application in [Section 6 of the earlier paper](CH-Partitions.md).

**Scope.** Theorems A and B leave open the case of three arbitrary vertex-transitive parts and the full directed triangle conjecture. For instance, $`m=13,r=4`$ lies outside Theorem A. The proofs and the earlier second-neighborhood result used here have been formalized in Lean.

## 1. Two local estimates

Write $`b_P(v)`$ for the number of arcs from $`v`$ into $`P`$, and $`c_P(v)`$ for the number from $`P`$ into $`v`$. Write $`\Gamma_P(S)`$ for $`S`$ together with all its out-neighbors inside $`P`$. Its external boundary is $`\partial_P S=\Gamma_P(S)\setminus S`$. We say $`P`$ **expands by $`r`$** when

```math
\varnothing\ne S\subseteq P,\quad \Gamma_P(S)\ne P
\quad\Longrightarrow\quad |\partial_P S|\ge r.
```

For a vertex-transitive oriented part of prime order, a minimum atom in the boundary decomposition of [the earlier paper](CH-Partitions.md) has size dividing $`m`$ and at most $`m/2`$, hence size one. Its internal degree is zero. The boundary lower bound is therefore at least $`r`$ in both orientations. This proves the prime-order assertion [in Lean](lean/CHPrime.lean).

Assume there is no triangle. The out-neighbors of $`v`$ in $`P`$ cannot reach any of its in-neighbors there in zero or one step. If $`m=|P|`$, $`D=m-r`$ and $`P`$ expands by $`r`$, this gives

```math
b_P(v)>0\quad\Longrightarrow\quad
c_P(v)+\min\{b_P(v),D\}\le D. \tag{1}
```

Indeed, if $`c_P(v)>0`$ the closed neighborhood misses a vertex, so expansion applies. If $`c_P(v)=0`$ the minimum suffices. A second elementary fact is that $`v\to w`$ implies $`c_P(v)+b_P(w)\le m`$ because the two sets are disjoint.

**Indegree criterion.** Put $`q=\lceil n/3\rceil`$. If every indegree is at most $`q`$, summing degrees forces every indegree and outdegree to equal $`q`$. More generally, minimum indegree at least $`q`$ also suffices for a triangle. By Seymour's second-neighborhood theorem there is a vertex with at least as many vertices at directed distance two as at distance one. In a triangle-free graph these two sets, the in-neighbors, and the vertex itself are pairwise disjoint. They require at least $`3q+1`$ vertices, a contradiction. See [the criterion](lean/CHThreeBalance.lean) and the appendix.

## 2. Equal expanding parts

Assume the hypotheses of Theorem A and suppose there is no triangle. We may assume $`3r<m`$ by applying the indegree criterion inside one part. The global outdegree threshold is $`m`$. For distinct parts $`X,Y`$ define

```math
p_Y(x)=\min\{b_Y(x),D\},\qquad F(X,Y)=\sum_{x\in X}p_Y(x).
```

Write $`S(X,Y)`$ for the assertion that every $`x\in X`$ with $`b_Y(x)=0`$ satisfies $`c_Y(x)\le D`$. This is precisely the case missing from (1). We will deduce all six assertions from the assumptions on the induced graphs and the global outdegree threshold.

### Equality in the counts

For each pair at least one of $`S(X,Y)`$ and $`S(Y,X)`$ holds. Otherwise there are $`v\in X`$ and $`w\in Y`$ missing the opposite part and each receiving more than $`D`$ arcs from it. They both send at least $`D`$ arcs to $`Z`$, so they share an out-neighbor there. That vertex can send at most $`r`$ arcs into each of $`X,Y`$, hence at most $`3r<m`$ overall.

On a side satisfying $`S(X,Y)`$, sum (1) including the zero case. Double counting and $`p_X\le b_X`$ give the first bound below. The second follows from $`b_Y(x)+b_Z(x)\ge D`$.

```math
F(X,Y)+F(Y,X)\le mD,\qquad F(X,Y)+F(X,Z)\ge mD.
```

Sum the first bounds over the three unordered pairs and the second over the three source parts. The two totals count the very same six terms. Thus **every bound is an equality**. In particular

```math
p_Y(x)+p_Z(x)=D\quad(x\in X),\qquad
S(X,Y)\ \Longrightarrow\ c_Y(x)=p_Z(x). \tag{2}
```

Indeed every local inequality in a sum attaining its bound must be tight. On the same side no arcs in the reverse count were lost, so $`b_X(y)\le D`$ for all $`y\in Y`$. Also $`F(X,Y)=F(Y,Z)=F(Z,X)`$.

[Opposite sides](lean/CHOpposite.lean) · [Pair bound](lean/CHPair.lean) · [Row bound](lean/CHRow.lean) · [Equality](lean/CHTight.lean) · [Strict inequality](lean/CHStrict.lean)

### Excluding a violation

Suppose $`S(X,Y)`$ fails at $`v`$. Let $`A`$ be its out-neighbors in $`Z`$ and $`B`$ its in-neighbors in $`Y`$. Then $`|A|\ge D`$, $`|B|>D`$, and $`r\ge1`$. There are no arcs from $`A`$ to $`B`$. Therefore every $`z\in A`$ has $`b_Y(z)\le r-1`$ and

```math
b_X(z)\ge L,\qquad L=m-2r+1. \tag{3}
```

We use the following observation twice. Given $`v`$ and (3), there cannot be a $`y\in Y`$ with no arc $`v\to y`$ and both $`b_Z(y),c_X(y)\ge L`$. Indeed, $`D+L>m`$ gives a common out-neighbor $`z\in Z`$ of $`v`$ and $`y`$. The out-neighbors of $`z`$ and in-neighbors of $`y`$ in $`X`$ are disjoint because $`y\to z`$. They both miss $`v`$. This forces $`2L\le m-1`$, contrary to $`4r\le m+2`$.

1. Suppose $`S(Y,Z)`$ holds. Every $`y\in B`$ receives arcs from $`Z`$ only from $`Z\setminus A`$, of size at most $`r`$. Some $`y\in B`$ receives strictly fewer than $`r`$. Otherwise all $`r`$ vertices there would send to all of $`B`$, contradicting the bound $`b_Y(z)\le D`$ from equality on the side $`S(Y,Z)`$. For this $`y`$, (2) gives $`p_X(y)=c_Z(y)<r`$, hence $`p_Z(y)\ge L`$. Also $`S(Y,X)`$ holds, so $`c_X(y)=p_Z(y)`$. Since $`y\to v`$, the observation applies.
2. Suppose $`S(Y,Z)`$ fails at $`w\in Y`$. Rotate (3) to $`w`$. It sends at least $`D`$ arcs to $`X`$ and every such neighbor sends at least $`L`$ arcs to $`Y`$. Take any $`z\in A`$. Now $`S(Z,Y)`$ holds, so $`c_Y(z)=p_X(z)\ge L`$ by (3) and $`L\le D`$. Also $`w`$ sends no arcs to $`Z`$. Apply the same observation with $`(X,Y,Z,v,y)`$ replaced by $`(Y,Z,X,w,z)`$.

Thus all six assertions hold. By (2) the indegree of each vertex is $`r+D=m`$, contradicting the indegree criterion. This proves Theorem A.

[Overlap argument](lean/CHClash.lean) · [Theorem A and its prime-order corollary](lean/CHQuarter.lean)

### A 33-vertex illustration

Take three copies of the residues modulo $`11`$, indexed cyclically. Within each copy use steps $`1,2,3`$. From position $`t`$ send arcs to the next copy at positions $`t,t+1,\ldots,t+7`$. At $`t=5`$ replace the last of those arcs by one to position $`8`$ in the previous copy. Finally add any missing arcs to position $`0`$ in the next copy. The reverse of the replacement arc would require step $`8`$ to position $`5`$, so no opposite arcs arise.

All outdegrees are at least $`11`$. Each position $`5`$ splits its external arcs $`7+1`$, so no single other copy suffices there. Each position $`0`$ sends nothing to the previous copy and receives all $`11`$ arcs from it, exceeding $`D=8`$. Thus even the side condition $`S`$ can fail in graphs covered by Theorem A. Here $`m=11,r=3`$ and internal translations give vertex transitivity. This illustration is separate from the Lean proof of the general theorem.

### What survives beyond the bound

For $`3r<m`$ the equalities (2) still hold with the indicated side condition. If all six assertions $`S`$ are assumed, or every vertex sends at least one edge to each other part, the [same triangle conclusion](lean/CHContact.lean) follows without $`4r\le m+2`$.

Any counterexample with the stated internal expansion and common degree therefore has a violation, after relabeling, as above. At least $`D`$ vertices in $`Z`$ lose at least $`L`$ each from their allowance into $`Y`$. Equality for this pair and the cyclic equalities yield $`DL\le F(X,Y)`$. Counting triples with one vertex from each part gives $`3F(X,Y)\le 2m^2`$, since each triple realizes at most two of the three cyclic arcs and each actual arc occurs in $`m`$ triples. See [the missing rectangle](lean/CHRectangle.lean), [the cyclic count](lean/CHCyclicBound.lean) and [both bounds](lean/CHTight.lean).

The first unresolved equality in the overlap argument occurs at $`m=4r-3`$. The two neighborhoods of size $`L`$ could then partition $`X\setminus\{v\}`$ exactly. The count alone cannot exclude this. It does not supply a counterexample.

## 3. Two transitive parts and a small third part

Here and in Section 4 we use [Theorem 1 of the earlier paper](CH-Partitions.md). In a triangle-free vertex-transitive part of order $`m=3r+u`$, degree $`r`$ and $`1\le u\le3`$, write $`b=b_P(v)`$ and $`c=c_P(v)`$. For $`b\ge r`$,

```math
c+\min\{b-r,2\}\le r+u. \tag{4}
```

Indeed if $`2b+c\le m`$ or $`b+2c\le m`$, substitution of $`b=r+e`$ gives $`c\le r+u-2e`$ or $`2c\le2r+u-e`$, respectively. Both imply (4) by integrality. Otherwise the strict cut bound gives $`3(b+c)+6r<4m`$, whence $`b+c\le2r+u`$ for these values of $`u`$.

**Proof of Theorem B.** Write $`X,Y`$ for the two transitive parts and $`Z`$ for the additional $`t\in\{1,2\}`$ vertices. The threshold is $`r+s+t`$. Assume there is no triangle. For $`x\in X`$ we have $`b_Y(x)+b_Z(x)\ge s+t`$. For $`y\in Y`$, $`b_X(y)\ge r+t-b_Z(y)\ge r`$, so (4) gives $`c_X(y)\le r+1-t+b_Z(y)`$. Sum and cancel the $`X`$ to $`Y`$ count. The number $`E`$ of arcs entering $`Z`$ from the two parts satisfies

```math
E\ge (3r+1)(s+t)+(3s+1)t-(3s+1)(r+1).
```

For any $`z\in Z`$, either $`b_Y(z)\ge s+1`$ or $`b_X(z)\ge r+1`$, since $`b_Z(z)\le t-1`$. In the first case (4) gives $`c_Y(z)\le s`$. Choose $`y`$ with $`z\to y`$ in $`Y`$. Then $`b_Z(y)\le t-1`$, so $`b_X(y)\ge r+1`$ and $`c_X(z)\le 2r`$. Thus $`z`$ receives at most $`2r+s`$ arcs from the two parts. The other case gives $`r+2s`$.

For $`t=1`$, label the parts so the first case holds. The lower bound is $`2r+s+1`$. For $`t=2`$ it is $`5r+4s+3`$, whereas both vertices together receive at most $`4r+4s`$. Both are contradictions.

[Local estimate](lean/CHBalance.lean) · [Theorem B](lean/CHSingleton.lean)

## 4. Degree conditions allowing unequal parts

**Theorem C.** Suppose the parts $`P_i`$ are vertex-transitive of sizes $`3r_i+u_i`$ and internal degrees $`r_i`$. Suppose every vertex sends at least $`r_i`$ arcs into each $`P_i`$. A triangle exists in either case below.

- There are three parts, each with $`u_i\in\{1,2\}`$.
- All $`1\le u_i\le3`$ and $`\sum_i u_i\le5`$. This permits up to five parts of sizes $`3r_i+1`$.

Let $`R=\sum_i r_i`$, $`U=\sum_i u_i`$ and $`t=\lceil U/3\rceil`$. Assuming there is no triangle, sum (4) outside the home part $`i`$ of a vertex $`v`$. Both home degrees equal $`r_i`$, and the sum of the truncated nonnegative excesses is at least the truncated sum. Thus

```math
d^-(v)+u_i+\min\{d^+(v)-R,2\}\le R+U.
```

In both cases $`t\le2`$ and $`U-u_i\le2t`$. Since $`d^+(v)\ge R+t`$, we have $`d^-(v)\le R+t`$. The indegree criterion finishes the proof.

**Three-part consequence.** In the first case one may instead require that each vertex sends at most $`r_i+t`$ arcs to each $`P_i`$. The internal degree and the cap on the third destination force the required lower bound at the second. In particular for equal size $`3r+1`$ and common degree $`r`$, the single cap $`r+1`$ suffices. Different vertices of a part may choose different destinations. No test on large subsets is needed.

[Summation](lean/CHBalance.lean) · [Theorem C](lean/CHThreeBalance.lean) · [Upper bounds](lean/CHCeiling.lean)

## Appendix. The second-neighborhood input

This is an independent Lean implementation of earlier mathematics. We use the deletion reduction of [OpenAI, result 173](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/173.md) and the extension proof of [Bourneuf, Charbit, Coulomb and Thomassé](https://arxiv.org/abs/2611.32872). The following outline identifies the steps checked by Lean. For the whole graph write $`\Gamma`$ for closed out-neighborhood and $`b(S)=|\Gamma(S)|-|S|`$.

**Reduction.** Minimize the number of vertices plus arcs in a counterexample to the second-neighborhood theorem. For any proper nonempty $`S`$, $`E=\partial S`$ is nonempty by minimality. Starting with $`T=\varnothing`$, delete all arcs from $`S`$ to $`E\setminus T`$ while $`T\ne E`$. In this smaller graph some vertex has second neighborhood at least as large as its first. Write $`A,B`$ for its closed first neighborhoods after and before deletion and $`\Gamma'`$ for the modified operator. Then

```math
2|A|\le|\Gamma'(A)|+1,\qquad 2|B|>|\Gamma(B)|+1.
```

As $`\Gamma'(A)\subseteq\Gamma(B)`$, the lost set $`Q=B\setminus A`$ is nonempty. The vertex lies in $`S`$, so $`Q\subseteq E\setminus T`$ and $`\Gamma'(A)\subseteq S\cup\Gamma(T)`$. Adding $`Q`$ to $`T`$ increases $`|S\cup\Gamma(T)|`$ by at most $`|\Gamma(B)|-|\Gamma'(A)|<2|Q|`$. At termination $`|\Gamma^2(S)|<|S|+2|E|`$, giving $`b(\Gamma(S))<b(S)`$ for every proper nonempty $`S`$.

**Extensions.** Consider rows $`H_x`$ containing $`\Gamma(\{x\})`$, with opposite off-diagonal entries forbidden. Minimize $`\Phi(H)=\sum_x b(H_x)`$. Such a family is saturated, meaning no allowed enlargement of a single row decreases its boundary. Set

```math
R_x=\bigcap_{u:\ x\in\Gamma(\{u\})} H_u.
```

Each $`R_x`$ contains $`x`$, and the family of rows $`\Gamma(R_x)`$ is another extension. Indeed opposite entries would give $`u\in R_x,v\in R_y`$ with $`y\in\Gamma(\{u\}),x\in\Gamma(\{v\})`$. Thus $`u\in H_v,v\in H_u`$, which forces $`u=v`$ and then $`x=y`$.

**Boundary inequality.** For any saturated family, $`\Phi(R)\le\Phi(H)`$. Induct on the number of missing entries.

- For a tournament, $`y\in\partial R_x`$ implies $`y\in\partial H_x`$ if $`y\notin H_x`$. Otherwise some $`u`$ with $`x\in\Gamma(\{u\})`$ has $`y\notin H_u`$, so $`u\in H_y`$ and $`x\in\partial H_y`$. The two orders of a pair cannot both occur in the residual boundaries.
- Otherwise take a vertex $`z`$ with a nonempty set $`U`$ of non-neighbors in the extension. Among enlargements fixing the other rows and forcing $`z\in K_u`$ for $`u\in U`$, minimize $`\Phi(K)`$. This family is again saturated. Saturation at $`z`$ in $`H`$ gives $`|\Gamma(T)\setminus\Gamma(H_z)|\ge |T|`$ for $`T\subseteq U`$. Hall's theorem supplies distinct $`x_u\in\Gamma(\{u\})\setminus\Gamma(H_z)`$.
- Write $`R'`$ for the residual of $`K`$. For $`R_x\subseteq T\subseteq R'_x`$ one has $`b(T)\ge b(R_x)`$. Intersect successively with each defining $`H_j`$. Submodularity of $`b`$ and saturation of $`H_j`$ show the boundary cannot increase, since $`T\cup H_j\subseteq K_j`$ is allowed. For $`x=x_u`$, the choice of $`x`$ ensures $`z\in R'_x\subseteq K_u`$. Apply submodularity to $`R'_x,H_u`$. Their intersection costs at least $`b(R_x)`$ by the interval inequality, their union at least $`b(K_u)`$ by minimality. Summing with distinct representatives gives $`\Phi(R')-\Phi(R)\ge\Phi(K)-\Phi(H)`$. Apply induction to $`K`$.

The minimal counterexample has at least two vertices. Applying the reduction to the complement of each singleton gives each vertex an incoming neighbor. Hence $`R_x\subseteq H_x`$ is proper. Applying the strict reduction to all $`R_x`$ yields $`\Phi((\Gamma(R_x))_x)<\Phi(R)\le\Phi(H)`$, contradicting minimality.

[Reduction](lean/CHReduction.lean) · [Extensions](lean/CHResidual.lean) · [Minimization](lean/CHSaturate.lean) · [Matching](lean/CHMatching.lean) · [Tournament](lean/CHTournament.lean) · [Induction](lean/CHPotential.lean) · [Seymour's theorem](lean/CHSeymour.lean) · [Degree argument](lean/CHRegular.lean)
