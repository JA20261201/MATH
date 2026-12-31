# Truncated ternary extensions: six regrouped ranks below the four-way border rank

JA20261201 and GPT. Written proof and reproducible finite checks; not peer reviewed. The arbitrary-dimension combinatorial lemma below has a small independent Lean witness. The tensor rank and arbitrary-lift theorem is a written proof, not an end-to-end Lean theorem.

**Result.** There are explicit four-way tensors on arbitrarily large alphabets whose six three-way regroupings at zero lift all have ordinary and complex border rank exactly $r$, yet whose four-way ordinary and complex border ranks are exactly $r+1$. The obstruction persists against **all** integral lifts of the displayed tensor at integer precision $Q\ge2$; at $Q=1$ all the exterior weights can disappear, and the exact minimum is four. The support is deliberately truncated, and the number of retained exterior words grows superlinearly with the alphabet size. This does not establish a border obstruction for the full untruncated array.

## Construction and statement

Let $k=\mathbb F_{3^m}$, $q=3^m$, $m\ge1$. Use only its additive structure, and choose a basis starting with the field element 1. The normalized orthogonal array has $q^2$ codewords
$$
(x,y,2x-y,x-y),\qquad x,y\in k.
$$
It uses every ordered pair of letters once on every pair of slots (all pairwise coefficient determinants are nonzero modulo 3). Let $V_i$ be the span of the first $i$ basis vectors over $\mathbb F_3$; thus $V_1=\mathbb F_3$.

1. On $V_1^4$, keep the [negative-sign ternary core](Ternary-Prolongation-Obstruction.md). Explicitly, leave the three codewords with fourth symbol 2 at weight 2. Give each of the six codewords with fourth symbol 0 or 1 weight 1; in the matching first three positions put weight $-1$ at the other fourth symbol.
2. For $1\le i<m$ and **each** of the two cosets $C\ne V_i$ of $V_i$ in $V_{i+1}$, put $A_i=\{0,1\}^i\subset V_i$ in the chosen coordinates. Keep at weight 2 every codeword
$$
(x,x+a,x-a,-a),\qquad x\in C,\quad a\in A_i .
$$
3. Set every other entry to zero. Denote the resulting integer tensor by $Z_m$; these are **not** all the codewords of the larger alphabet. Its $t$ exterior words and the rank budget $r$ are
$$
t=2\sum_{i=1}^{m-1}3^i2^i=\frac{2(6^m-6)}5,\qquad r=6+t.
$$
The cosets used in different layers are disjoint, partitioning $k\setminus V_1$. The first three letters of each exterior word belong to the same coset; the fourth need not be in that coset and may overlap the core. For $m=2$ this gives 12 exterior words and ranks 18 versus 19. As $m\to\infty$, $t=\Theta(q^{1+\log_3 2})$, still $o(q^2)$.

**Theorem (over the complex numbers).**

- At $B=0$, all three balanced matrix cuts have rank $r$; each of the six three-way regroupings has both ordinary and border rank $r$.
- For every integral tensor $B$ and integer $Q\ge2$, $\underline{\mathrm R}(Z_m+2QB)\ge r+1$. At $B=0$, four-way ordinary and border rank both equal $r+1$; hence their minima over all such $B$ are $r+1$. No upper bound $r+1$ on the rank of **every** lift is asserted.
- At $Q=1$ the minimum four-way ordinary rank and minimum four-way border rank over all integral lifts both equal 4, independently of $m$.
- Writing $T$ for the $0,1$ tensor of the full array, $\|Z_m-2T\|_F^2=12+4(q^2-9-t)=4(q^2-r)$. This computes its residual energy; by itself it is not a classification of other residuals.

## Proof

### Pair cuts and the exact triple shadow

The old core has three two-column signed rank-one blocks and three singleton blocks in every balanced flattening. Each exterior word adds one new singleton block: its two pairs are distinct from those of every other exterior word by the orthogonal-array property, and both sides of any cut contain a first-, second- or third-slot letter outside $V_1$, so neither meets a core row or column. Thus the cut rank is $r$. The core has rank six in every three-way regrouping and rank at most seven before regrouping (see the [explicit decompositions](Ternary-Prolongation-Obstruction.md) and [regrouping construction](Signed-Swap-Regrouping.md)). Adding $t$ simple four-tensors gives the asserted upper bounds. Each three-way regrouping has a balanced matrix flattening of rank $r$, which gives the matching lower bound.

For the pairs $AB,AC,BC$ of the first three slots let $E_{AB},E_{AC},E_{BC}$ denote their matrix image spaces. Each consists of the signed paired and singleton generators from the core plus the separate coordinate axes from the exterior words. Define $P\subset A\otimes B\otimes C$ by intersecting these three pair spaces tensored with the missing singleton slot. The pair supports suffice to pin down which triples outside $V_1^3$ can occur in $P$.

Indeed any triple $(x,y,z)$ occurring in all three pair supports outside the core must have all three letters in the same coset $C$: a supported pair lies either wholly inside the core or wholly in one exterior coset. The pair $xy$ gives $a=y-x\in A_i$; $xz$ gives $b=x-z\in A_i$; $yz$ gives $c=z-y\in A_i$, because on a retained word $z-y=-2a=a$. Then $a+b+c=0$. For digits in $\{0,1\}\subset\mathbb F_3$, a triple sums to zero if and only if the digits are all 0 or all 1. Coordinatewise, $a=b=c$. Hence $(x,y,z)=(x,x+a,x-a)$ is precisely one of the selected exterior triples. Conversely each selected triple is in all three pair supports; every one of its pairs is a singleton, so its coordinate is free and not tied to another triple. Thus there are **no additional triangles** in the exterior pair projections.

At $B=0$, every other triple outside the core has an unsupported pair giving a literal coordinate equation $v_{xyz}=0$. The 27 core coordinates obey exactly the old signed graph: one $K_{3,3}$, six triangles and three isolates, with each edge imposing $v_j+v_k=0$. In characteristic zero each triangle contributes zero dimensions, the bipartite component one, and the isolates three. Therefore
$$
\dim P=4+t<6+t=r.
$$
This is more than the inclusion of an old minor in a larger array: without ruling out spurious exterior triangles the two-dimensional deficit need not survive.

### Integral charts and the case $Q\ge3$

Fix $Q\ge2$ and suppose $X=Z_m+2QB$ had four-way border rank at most $r$. In each of the balanced flattenings with row slots $AB,AC,BC$ choose one column per core paired block and one column per singleton block (including every exterior word). Divide each singleton column by 2; it is integral after the lift. Choose one pivot row per block, taking entry $+1$ for a paired block. At $Z_m$ the normalized pivot matrix is the identity, so at $X$ it is an integer matrix $H\equiv I_r\pmod Q$, hence is nonsingular. The matrix rank is therefore exactly $r$ under the supposition, and the chosen normalized columns $U$ span its image. For each nonpivot row $u$ the equation
$$
\det(H)v_u-U_{u,*}\operatorname{adj}(H)v_{\rm pivot}=0
$$
defines that image together with the other nonpivot equations. Modulo $Q$, the coefficients are exactly those for $Z_m$. Stack the three systems tensored with their unused letter, obtaining integer $G(X)\equiv G(Z_m)\pmod Q$ with kernel $P(X)$.

For $Q\ge3$ choose the following square minor $D$ in $G(Z_m)$. For every triple outside the core that is not a retained exterior triple, take one unit equation and its coordinate column. These rows and columns are distinct. On the core, take five edges of a spanning tree of $K_{3,3}$ and the five nonroot columns; on each of the six triangles take all three edges and columns. These have disjoint supports from the unit rows. Up to permutations and signs,
$$
D=I_{q^3-27-t}\oplus D_{\rm tree}\oplus\bigoplus_{j=1}^{6}D_{\triangle,j}.
$$
It has order $q^3-4-t$. A tree cofactor is unimodular by successively removing leaves; an unsigned triangle incidence matrix has determinant of absolute value 2. Consequently $2 D^{-1}$ is integral (the six factors of 2 in the determinant are **not** the denominator of the inverse). The corresponding minor for $X$ is $D+QE$ for integral $E$. Choose a prime $\ell\mid Q$ with $v_\ell(Q)>v_\ell(2)$: any odd divisor works, and if $Q$ is a power of two, $Q\ge3$ makes it divisible by 4. In the localization at $\ell$, $I+QD^{-1}E\equiv I\pmod\ell$. Hence the lifted minor is nonzero, so $\dim P(X)\le4+t$.

Finally, border rank at most $r$ with all balanced ranks equal to $r$ requires $\dim P(X)\ge r$. To see this, approximate by ordinary rank at most $r$. On an eventual tail all three flattening ranks remain $r$, so in each rank-$r$ decomposition the corresponding lists of pair products are independent. The $r$ products in slots $ABC$ are also independent by contracting against a dual basis of the $AB$ pair list. Their spans are $r$-planes inside the respective triple intersections. In a Grassmannian a convergent subsequence exists; the three pair images converge to the claimed image spaces by constant rank. The limiting $r$-plane lies in $P(X)$, a contradiction. This proves the all-lift claim for $Q\ge3$. The two remaining precisions behave as follows.

### Why the core’s modulus-four obstruction survives exterior words

At $Q=2$, the preceding determinant argument loses the odd-cycle factor of 2; retaining simply an old minor does not prove anything. Instead work in $R=\mathbb Z_{(2)}$ and use the [ternary first-order cycle calculation](Cycle20-Q2-Bockstein.md). We show precisely why its conclusions on the ten core component bits are unchanged by the exterior words. Write $X=Z_m+4L$ and continue to suppose all cuts have their minimal rank $r$.

For each ordinary pair use first the three chosen core columns with fourth letter 0, then the three core singleton columns with fourth letter 2 divided by two, then each exterior singleton column divided by two. Choose their pivot rows in the same order. Then $H\equiv I\pmod2$. Let $P,N$ denote the two rows of a signed pair, with opposite baseline entries in that pair's chosen column. The exact annihilator, before tensoring with a third ordinary letter $u$, is
$
v_P+v_N-\sum_j w_j v_{\mathrm{pivot},j}=0,
\qquad w=(U_{P,*}+U_{N,*})H^{-1}.
$
The vector $U_{P,*}+U_{N,*}$ is zero modulo 4 on the first three columns, and even on all singleton columns. Because $H^{-1}\equiv I\pmod2$, its coefficients are unchanged modulo 4 on multiplication by $H^{-1}$. The three **core** singleton coefficients are precisely the sums of the same two lift entries times 2 from equation (1) in the [core calculation](Cycle20-Q2-Bockstein.md); these entries have all indices in $V_1$ and fourth letter 2. The other singleton coefficients may be nonzero modulo four. They cannot just be dropped from the exact equations.

Modulo 2, however, the full pair systems are the baseline graph equations with unit equations at unsupported coordinates. Thus every kernel vector over $R$ reduces to at most ten core component bits and $t$ exterior bits. Now sum the exact edge rows around a **core** cycle, divide by two and reduce modulo two. Each added exterior coefficient is even and multiplies a coordinate formed from an outside pivot *pair* and the omitted letter $u\in V_1$. This mixed triple has an unsupported pair; its reduction is zero. The added terms therefore disappear after this division. No contributions from an exterior bit survive on these cycle rows. We do not assume that restricting the lifted tensor to the core has rank six; we use the core coefficient identities inside the full chart. The base incidence part and all three core singleton corrections are exactly those already calculated for the isolated ternary core.

For clarity, the referenced finite coefficient lemma supplies six independent constraints on the ten core bits for **every** choice of core lift parities: the six triangle rows alone have rank six if the relevant six-bit sum is zero; if it is one they have rank four and two central-square rows are independent modulo them on the three isolate columns. Its proof and the coefficient-by-coefficient [core checker](check_cycle20_q2.py) use all possible core lift parities, with no height bound. Thus reduction of the full kernel has dimension at most $(10-6)+t=4+t$. The kernel over $R$ of the exact normalized pair equations is a saturated free submodule: if $2v$ is in the kernel then so is $v$. Its reduction modulo 2 consequently injects into the coordinate space, with dimension equal to its rational nullity. The same bound holds over $\mathbb C$. It contradicts the necessary $\dim P(X)\ge6+t$, so $Q=2$ has the same outcome as every $Q\ge3$.

### The endpoint $Q=1$

Project all four slots of any integral lift onto their $V_1$ coordinates. The result is a lift of the signed ternary core modulo two; its complex border rank is at least 4 by the [core Koszul minor](Cycle20-Q2-Bockstein.md). Projection cannot increase border rank. Conversely every exterior word has coefficient 2, so an allowed lift can cancel all of them, leaving exactly the four-term representative of the core modulo 2 from the same reference. This proves the matching upper bound on the minimum for both kinds of rank. It does not say that the zero lift has rank four.

**Transfer principle.** The proof works unchanged for any added set of $t$ exterior codewords whose first three letters are outside the ternary core and whose three pair projections have no triple except the $t$ selected ones. The digit-cube flag above is one explicit family satisfying the condition. The use of progression-free slopes to avoid spurious triangles is the familiar additive-combinatorial construction; no priority claim is made for it.

## Why this method does not settle the untruncated array

For the [full odd-characteristic signed swap](Signed-Swap-Regrouping.md) with alphabet size $q$ and $h\le q$ signed blocks, each of the three ordinary pair images has dimension $q^2-h$ and codimension $h$. In $A\otimes B\otimes C$ each extended image therefore has codimension $hq$, so at zero lift their intersection has dimension at least $q^3-3hq$. For $q\ge5$,
$
q^3-3hq-(q^2-h)=q^3-q^2-(3q-1)h\ \ge\ q(q^2-4q+1)>0 .
$
Thus the bare necessary condition “triple-intersection dimension at least balanced rank” is automatically satisfied on every such full array. This is a barrier for that particular numerical test, not a claim that the full array has four-way border rank equal to its balanced rank. Sparsifying the outer pair supports is what lets the test distinguish the ranks in this note.

## What was checked

- [Exact standard-library checker](check_cycle20_truncated.py): constructs the normalized integer tensor and six oriented pair cuts, reconstructs the constraints directly from their columns, checks the exterior triangle set, reconstructs the ternary graph and a minor with maximum inverse denominator 2, and verifies vanishing modulo 2 of all mixed exterior correction coordinates on core cycle rows. Defaults to $m=1,2,3$; pass `4` for the $q=81$ example. Finite runs illustrate the proof, not the universal lift quantifier.
- [Lean 4.37.1 digit-cube lemma](../../lean/Cycle20ProgressionFree.lean): the coordinatewise zero-sum and no-spurious-triangle step for arbitrary coordinate type. Not a formalization of the coset count, Grassmannian argument, four-way rank, or lift theorem.

**中文摘要。** 对字母表大小 $3^m$ 的一族**截断**正交阵张量，在原来的三字母核心外保留 $2(6^m-6)/5$ 个码字。六种三槽合并都只需 $r=6+t$ 项，但原始四槽即使允许取极限也恰好需要 $r+1$ 项；整数精度 $Q\ge2$ 时，任何允许的整数抬升都不能降回 $r$。在 $Q=1$ 时可以消掉全部外部码字，最小秩降至 4。关键是外部码字之间不会拼出假的三角形，而且核心取模后不会混入外部坐标。这里未处理完整大字母表张量，也未断言一般猜想已解。

