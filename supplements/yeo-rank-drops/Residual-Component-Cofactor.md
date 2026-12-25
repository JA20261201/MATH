# Residual-component payment for omitted rows and columns

JA20261201 and GPT · 25 December 2026. Ordinary mathematical proof, not a full Lean verification or peer review.

## Uniform theorem

Let a weakly connected block of order $`m`$ of an integral matrix $`A`$ be given, $`C=dI+A`$, $`g=\dim\ker C>0`$, $`d\ge3`$ integral. Use one directed signed unit arc per unit of absolute coefficient, including loops and parallel arcs. Let $`\sigma=\sum_{ij}(|a_{ij}|^2-|a_{ij}|)`$ and $`\lambda=1+1/d`$. For a left and right coordinate-evaluation basis $`I,J`$ of the respective rational nullspaces, let $`P_I,R_J`$ be the unsigned primitive Plücker coordinates of their saturated integer lattices. For a single undirected spanning tree $`T`$, write $`B(I,J,T)`$ for the number of individual non-tree arcs in the union of rows $`I`$ and columns $`J`$, each counted once. The legal normalized cofactor resource is the maximum
```math
K=\max_{I,J,T}\{\sigma+B(I,J,T)+\log_\lambda(P_IR_J)\}.
```
Put $`\gamma=\min(d-1,\log_\lambda 2)`$. Then
```math
K\ \ge\ (d+1)g+\gamma-1 .
```
In particular at $`d=4`$, $`K\ge5g+2`$, with no restriction on global nullity, the local filtration increments, kernel heights, or the overlap between left and right coordinate supports. The example $`A=-J_4`$ has $`g=1`$ and maximum exactly seven: an omitted row and column in the all-unit matrix cover seven cells; choosing the same row and column may disconnect an isolated vertex, but choosing **different** row and column leaves the undirected unmarked graph connected (e.g. through the unmarked reverse arcs), so all seven can be avoided. Both heights equal one and the slack is zero.

## 1. Choose all left pivot rows before selecting a tree

Use the opposing strong-block filtrations of [Cographic pivot packing](Cographic-Pivot-Packing.md) and [filtered Plücker factorization](Filtered-Plucker-Factorization.md). The local projected left and right spaces on each original strong block $`D`$ have dimensions $`l_D,r_D`$, each bounded by the full nullity $`k_D=\dim\ker(dI+A_D)`$; their respective sums are $`g`$. Let $`u_L,u_R`$ count those strong blocks with $`k_D=1`$ and respectively a nonzero left or right increment. Transposition exchanges the two counts and preserves the maximum resource, so orient the argument with $`u_L\le u_R`$.

For any nonzero subspace of the local left nullspace, an eligible evaluation row has original outgoing degree inside $`D`$ at least $`d`$, and at least $`d+1`$ when $`k_D\ge2`$. This is the higher-degree-first-pivot lemma of the cited note: restrict to the union of the supports, take a diagonal strong block carrying eigenvalue $`-d`$, and apply Perron to its absolute matrix. If all eligible degrees in the original block were at most $`d`$, equality forces that subblock to have all internal degrees $`d`$, no outgoing arcs in the original block, and hence to be the whole original block. Every nonzero eigenvector then has strictly positive coordinate moduli, impossible for full eigenspace dimension at least two. The $`d`$ bound alone is the ordinary row norm argument. Reapply to the subspace annihilating the preceding row evaluations, **without deleting arcs at these stages**. Thus all $`l_D`$ independent rows in each block can be chosen at the indicated original degrees. Their union $`I`$ is a global left basis.

Mark **all internal outgoing** units from these selected rows in their respective original strong blocks. No cross-block arc is marked. The marked set $`M`$ has at least $`(d+1)g-u_L`$ units. Let $`U`$ run over the $`c`$ weak components surviving after removal of $`M`$. Every such component contains a selected row: from a vertex in a selected block follow a directed path to the first selected row before any of its outgoing arcs is used. Blocks without a selected row retain their entire internal graph and all external arcs; a weak path in the original condensation graph to the first selected block enters a surviving portion of that block containing a selected row. Fix a spanning tree in each residual component and join these by exactly $`c-1`$ marked arcs in a tree of the contraction. This gives one common tree $`T`$. It leaves at least
```math
B_0=(d+1)g-u_L-c+1
```
marked units outside it. No later step will change this tree.

## 2. Local payment on a fixed tree

Suppose a right nullspace on a set of labels has a primitive coordinate basis minor of magnitude at least two. Selecting it yields at least $`\log_\lambda 2`$ through its height. In the other case every nonzero primitive full coordinate minor has magnitude one. A hyperplane spanned by evaluation rows then has a signed-flat annihilator vector: choose a basis of the hyperplane among evaluations and take its signed determinants with each evaluation. This produces a nonzero nullspace vector whose entries on its support $`S`$ are all $`+1`$ or $`-1`$. The same is true in dimension one with the empty hyperplane.

Suppose at most one chosen row lies in this support and the vector solves the local right corrected equation. Set $`n=|S|`$. Every row in $`S`$ has absolute mass at least $`d`$ into columns of $`S`$. If $`n<d`$, the slack of entries of $`S\times S`$ alone is at least $`2n(d-n)\ge d-1`$: in a row there are at most $`n`$ nonzeros and each positive absolute coefficient $`x`$ satisfies $`x(x-1)\ge 2(x-1)`$. Otherwise, at least $`d(n-1)`$ signed units internal to $`S`$ come from nonselected rows. None is in $`M`$. At most $`n-1`$ such arcs belong to the fixed tree. Some eligible column $`j\in S`$ therefore contains at least
```math
\left\lceil (d-1)(n-1)/n\right\rceil=d-1
```
additional unmarked non-tree units. Its nonzero evaluation extends to a right coordinate basis. Either route pays at least $`\gamma`$. For the slack route any valid local basis suffices. Only local slack, local height or unmarked non-tree units are charged, never the same arc twice.

## 3. Two alternative right bases

First split by the residual components $`U`$. Every row of $`C`$ outside $`I`$ is supported wholly in its residual component. Those rows are independent: a dependence supported outside $`I`$ would be a left null vector vanishing on the left evaluation basis. There are exactly $`m-g=\mathrm{rank} C`$ of them. Therefore their constraints have **the same kernel as the original matrix**. In a piece $`U`$ the surviving nonselected row equations are independent and number $`|U|-s_U`$, where $`s_U=|U\cap I|\ge1`$. The full right kernel consequently splits across disjoint labels into rational pieces of dimension $`s_U`$, and its saturated integer lattice splits as their direct sum as well. Local primitive maximal minors for the concatenated basis multiply.

In each such piece of dimension $`s=s_U`$, use a maximizer when the height is at least two. Otherwise take a represented hyperplane containing the evaluations of any $`s-1`$ of its $`s`$ chosen labels (extend their span to a represented hyperplane). The support of its signed-flat vector meets the set of chosen labels in at most one vertex and solves the original right equation after extension by zero. Section 2 applies, independently across disjoint pieces. Hence there is a legal global right basis giving $`K\ge B_0+\gamma c`$.

Alternatively use the *original* strong blocks. Each of the $`u_R`$ blocks has a one-dimensional projected right space solving its local diagonal equation and at most one selected left row. A primitive generator with a coordinate of magnitude at least two pays by choosing that coordinate; otherwise its support is signed-flat and Section 2 applies within the original strong block. Contributions from different blocks use disjoint internal arcs and slack. Fill the remaining original-block projected right bases arbitrarily. The opposing reverse filtration makes their union a global right evaluation basis, and its primitive height is **at least** the product of local primitive coordinates: a basis adapted to the saturated-lattice filtration projects to a finite-index sublattice on each slice and has a block triangular coordinate minor. Thus this alternative gives $`K\ge B_0+\gamma u_R`$.

These two lower bounds need not use the same right basis. Choose the better **whole** right basis, keeping the original $`I,T`$, to get
```math
K\ge (d+1)g+1+\gamma\max(c,u_R)-c-u_L
\ge (d+1)g+1+(\gamma-2)\max(c,u_R).
```
Here $`\gamma\ge2`$ for $`d\ge3`$, $`c\ge1`$ and $`u_L\le u_R`$. This proves the theorem.

## 4. Interpretation

The resource enters both original maximal-minor bounds with **the same** $`\alpha K`$, $`\alpha=\log_d(1+1/d)`$; see [normalized null cofactor](Normalized-Null-Cofactor.md). It includes only an actually avoided signed unit, an existing quadratic-versus-unit energy slack, or the primitive divisor of the same maximal minor. It neither factors the Smith invariants across the residual pieces nor asserts that all pieces carry a high Smith factor. It applies to singular blocks independent of precision, and does not settle the unrestricted $`d=4,q=33`$ problem.

[Exact finite regression](evidence/residual-component-cofactor.py) · [native receipt](evidence/residual-component-cofactor.log). These tests check 192 connected integer examples, not the universe of all matrices.

**Later forest refinement.** [Directed-forest transport](Directed-Forest-Transport.md) and [low-block repayment](Forest-Low-Block-Repayment.md) give K≥5g+1+max(1,(11g+8)/67) at d=4, strengthening the resource without a restriction on overlap.
