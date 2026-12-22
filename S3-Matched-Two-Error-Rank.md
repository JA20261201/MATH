# The eventual matched two-error rank of the multiplication tensor of S₃

> 本文给出六项构造和渐近下界。两篇补充证明依次给出 [q ≥ 60](S3-Effective-Precision-Threshold.md) 和 [q ≥ 16](S3-Precision-Threshold-16.md) 的充分条件。最小门槛仍未知。

**JA20261201（世界观测者）and GPT**  
Research preprint · 21 December 2026 · computer-assisted proof · not peer reviewed

**中文摘要。** 在六元素置换群 S₃ 的原始乘法表上，同时允许限定精度的整数倍修正和小实误差，最少需要几个乘积项？我们构造了任意精度都可行的六项近似，并证明精度充分高时不可能只用五项。因此最终答案恰为六。证明的下界结合整数残差的有限性、三个展开方向的核以及可用普通电脑复算的有限枚举。结论不包含一个具体的起始精度，也不是 Lean 形式化认证。

**Abstract.** We determine the eventual optimum for a fixed, entrywise integral two-error approximation problem for the six-element group multiplication tensor. The ordinary complex rank is nine. On a dyadic grid, with unbounded integral corrections at the dual precision and relative Frobenius error at most one grid-step, the eventual minimum complex CP rank is six. The upper bound is explicit at every positive precision. For the lower bound, a hypothetical sequence of five-term tensors would give a bounded integral first residual admitting three compatible two-adic kernel lifts. Fiber-counting, the two-dimensional rational representation of S₃, and reproducible finite certificates rule out such a residual. This is an asymptotic statement for this group and norm budget, not an effective threshold or a theorem about general groups.

## 1. Statement

Write $`G=S_3`$, $`T_{g,h,k}=\mathbf 1_{gh=k}`$ in the group-element bases, and $`Q=2^q`$, $`q`$ a positive integer. Let $`m(q)`$ be the minimum complex CP rank (the least number of outer products of three complex vectors) over tensors $`A`$ satisfying

```math
QA\in\mathbb Z^{6\times6\times6},\qquad
 A=T+QB+E,\quad B\in\mathbb Z^{6\times6\times6},\quad \|E\|_F\le 6/Q .
```

There is no height bound on $`B`$, and no symmetry is imposed on the approximant. The ambient basis matters. The norm of $`T`$ is $`6`$, since it has exactly 36 entries equal to one.

**Theorem.** For every $`q\ge1`$, $`m(q)\le6`$. There exists $`q_0`$ such that $`m(q)=6`$ for every $`q\ge q_0`$.

We do not determine $`q_0`$ or all small-precision optima. For comparison, the exact rank of $`T`$ over $`\mathbb C`$ is nine: $`\mathbb C[S_3]\simeq\mathbb C\oplus\mathbb C\oplus M_2(\mathbb C)`$, Strassen's seven products for $`M_2`$ give the upper bound, and the Alder–Strassen algebra-multiplication rank bound gives $`2\cdot6-3=9`$. No border-rank additivity for sums is assumed.

## 2. A uniform six-term witness

Let $`H_3=A_3\cong C_3`$, let $`s`$ be a transposition, and let $`P_g`$ denote the six-by-six left-regular permutation matrix. For every $`h\in H_3`$, give $`A`$ the slices

```math
A_h=P_h+QP_{sh},\qquad A_{sh}=P_{sh}+Q^{-1}P_h=Q^{-1} A_h .
```

All entries lie on the required grid. Only the three low slices contribute to the small error; each has six entries of size $`1/Q`$, hence $`\|QE\|_F^2=18\le36`$. The high-slice additions belong to $`QB`$. The high slices have the common factor $`I+QP_s`$, invertible for $`Q>1`$. After removing it, the $`P_h`$ act as two copies of the regular representation of $`C_3`$. They are simultaneously diagonalizable over $`\mathbb C`$; the three low slices are already proportional. A tensor with all slice matrices simultaneously diagonal has at most six CP terms. Conversely the displayed slice $`A_e=I+QP_s`$ is nonsingular, so this particular witness has rank exactly six. This proves the upper bound.

## 3. Necessity in a putative rank-five sequence

For the lower bound work with the cyclically symmetric tensor $`T_{i,j,k}=\mathbf1_{ijk=e}`$, obtained by inversion of the third coordinate. Every coordinate permutation or sign change used below is an integer isometry. Enumerate permutations lexicographically as 012, 021, 102, 120, 201, 210, numbered from 0 to 5, with composition $`g\circ h`$. Write $`T_v(j,k)=v((jk)^{-1})`$.

Assume rank $`A\le5`$ for unbounded $`q`$. Put $`X=QA`$ and $`D=QE`$, an integral tensor with $`\|D\|_F^2\le36`$. Passing to a subsequence makes $`D`$ constant. Then $`X=D+QT+Q^2B\to D`$ in $`\mathbb Q_2`$. The complex border rank of $`D`$ is at most five: the Zariski closure of sums of five decomposable tensors is defined by rational polynomial equations, by eliminating the factors from a polynomial parametrization over $`\mathbb Q`$. Those equations pass to a rational two-adic limit. Equivalently, each linear rank test for border rank five used below can be passed directly to the limit by its integral minors.

### 3.1 Three limiting kernels and their lifts
In each leg choose a primitive integral 2-adic flattening-kernel vector x_n of X; compactness gives a nonzero x. Thus D_x=0 and T_x belongs to the Q2-linear span of the slices of D: D_{x_n}/Q tends to -T_x and finite-dimensional subspaces are closed. Likewise y,z, with D_α=T_x, D_β=T_y, D_γ=T_z for lifts. Double contraction gives T(x,y,.)=T(.,y,z)=T(x,.,z)=0. In the rational Wedderburn decomposition these are xy=yz=zx=0 (cyclic trace convention). They also give xβ=αy, yγ=βz, zα=γx.

If x has k nonzero group coordinates, T_x has 6k nonzero pairs. Each such D fiber must be nonempty. A singleton fiber lies in an x-zero coordinate. At least 12k-36 must be singletons. Hence k≠6; two kernels of size5 are impossible, since 24 entries in each of two unique-zero coordinate slices would force 42 overall (intersection only six). More sharply if k=5, all but one of its five values equal the same number up to sign: for each exceptional value, six fibers cost at least two. For a pure rank-one M2 kernel, a zero permits translating to x(g)=det(u,g u). Its even triple is (0,t,-t); the squared sums of the even/odd triples agree because rank one (use the irreducible plane as the Euclidean representation: the two three-orbits of a vector have identical frame operator; the identity has rational coefficients and holds over Q2). If k=5 at least two odd nonzero values equal ±t, forcing the third to vanish, contradiction. A pure matrix kernel must therefore use the orbit of a reflection eigenline: the 3-cycle has no rational-2-adic eigenline (z²+z+1 irreducible mod 2); a given projective line has stabilizer of size 1 or 2. Each pure matrix rank-one kernel has support 4 after translations.

## 4. Rigidity of two aligned supports
Let H={012,021}, S its complement. Suppose two successive kernels vanish exactly on H (up to a group basis translation preserving multiplication); fix the remaining index i. Each of the other contractions requires four nonzero rows and four nonzero columns of D_i. A row/column with any entry at an active coordinate S requires at least two such entries. If i∈H, the required rows and columns are all S. Count one per mixed H/S point and half for each incident active line at an SS point; at least eight entries. Equality forces no HH. If i∉H, the required rows and columns each have two H and two S elements. Enumerate all at-most-five subsets of the 36 pairs: keep those covering required lines and discarding fibers with exactly one S position. Precisely four five-point sets and none smaller: active S rows have two entries in one H column, active S columns two in one H row, and the two unused H positions meet in a singleton. This can also be proved by hand. Therefore all six slices saturate 36 exactly: 8,8,5,5,5,5; all entries ±1 and the last four have no SS support.

Three pure nonzero matrix kernels: cyclic zero-products give rank-one directed lines u→v→w→u. Since each pure kernel has a zero all three belong to one group orbit; translates make them the same, with a common reflection stabilizer H. Up to sign-character twists and inversions all normalized pure-kernel values are X=(0,0,1,1,-1,-1). When all zeros are H, the alternative symmetric count n_t (#points with t indices in S) yields n_0=n_3=0,n_1=12,n_2=24: there are 48 required mixed HS/SH lines and 24 required SS lines, giving 2n_1+n_2≥48 and n_2+1.5n_3≥24. Each required SS graph of ordered pairs with jk outside H is exactly two disjoint 2×2 squares. Each must be entirely assigned to one H index since at other axes a one-point active fiber cannot cancel. The six binary assignments choose n_2; remaining HS pairs uniquely fix n_1 (one entry for each choice of an S coordinate and leg). On singleton lines D_α=T_x forces ±1 signs of lifted H coefficients when the normalized target equals ±1. Enumerate six more binary signs, rejecting incompatibilities. If a coefficient is unused it can be assigned either sign. In the pure case exactly 64 of the 4096 assignments survive. A fixed Koszul on 18×18, three linear slice combinations with integer coefficients, has rank12 modulo 101 for every one, impossible if br(D)≤5. Reproduce with verify_s3_pure_kernels.py.

If a kernel is purely scalar, the only not-full support is one parity coset: both scalar coefficients are nonzero. The others are both pure M2 rank-one with zero product, hence consecutive lines in the same group orbit giving the above normalized H,H (global sign-twist addresses the other kind of reflection eigenline). In fixed first index two H slices, precisely one is nonzero in that parity kernel. D_x=0 therefore forbids SS entries there; the other H slice must exactly cover the eight SS targets with its full budget eight, and equals the corresponding target up to sign. The remaining H slice is completely determined by cancellation against the two nonzero outside H in that parity coset. In each outside-H slice two strip signs and the last singleton are fixed by H lift signs of the other two kernels (they occur singly on required lines). 896 candidates pass kernels/energy; adjoining a prescribed target slice has mod101 rank6 in at least one unfolding for each. See `verify_s3_exceptional_branches.py`.

If exactly one matrix block is zero this is the previous case; an invertible matrix block would force both other kernels purely scalar, subsequently to be disjoint single characters, which are dense, impossible. Otherwise all matrix projections are rank one. If two kernels are pure, after the above normalization their zero sets are aligned H, and the matrix part of the third is proportional to the same nilpotent matrix. A mixed third has coordinate form a+b·sign(g)+X(g), so at most two zeros (X on each parity has values 0,±1). Its SS target can only arise from the two H slices. If the third kernel does not vanish on both H, then those slices' SS supports coincide whenever both coefficients nonzero (or just the zero-coefficient slice remains if one nonzero), giving at most eight active SS pairs. But if ≤2 zeros, not both H, then among 16 SS pairs at most 4+2 are zero (each H product appears four times, each S product twice). Contradiction. Both H zero would force a=b=0.


## 5. The double-mixed case
There are at most two mixed kernels because scalar parts of the kernels have disjoint supports. After cyclic permutation, character twist, translations and (if necessary) order reversal/inversion, the pure kernel x is fixed with stabilization H. Write its matrix nilpotent via the line u, and the others with the shared intermediate line w. With f(g)=det(u,g w), the other vectors can be written y(g)=f(g)-a and z(g)=sign(g)(f(g^-1)-b), a,b nonzero (rescale). This uses det(g)=sign(g). The reflection in H acts by one sign on the determinant, thus f(g)=sign(g)^d h[g^-1(0)], d=0 or 1, h0+h1+h2=0. For d=0 the pure x is (0,0,1,-1,1,-1) up to scale; d=1 gives (0,0,1,1,-1,-1).
For d=0 with all h distinct, y,z have 4-support and y-zeros form a left H coset. Thus x,y are adjacent aligned zero sets: use the third vertex translation to make the coset H too. The coverage argument above forces z-zeros also exactly H (otherwise >8 SS targets). Once all zeros are aligned H, each SS square contributes all four products in S, and is assigned a single H index. Consequently each kernel is constant up to sign over S. The even and odd sums of a mixed trivial vector are equal and nonzero, so both remaining values per parity coincide and y is a multiple of 1_S. Similarly z is proportional to sign·1_S. Exhausting six support labels and six sign choices rejects every candidate. This also handles the three translated finite aligned cases. For d=1 if the three absolute values are distinct and nonzero, a nonzero level has only one preimage: both mixed kernels would have size5. Otherwise h must be a permutation and scale of (1,1,-2) or (1,-1,0). For d=0 repeated values give (1,1,-2) likewise. 
verify_s3_local_costs.cjs enumerates these 96 exceptional triples (including those with one support-five mixed kernel). For any fixed i in one mode the residual 6×6 sheet U has left and right kernels y,z, and output target vectors T_z(i,.) in col(U) and T_y(.,i) in row(U). Local enumeration exhausts signed integer arrays of squared norm≤8 using row-by-row recursion and exact kernels. Every missed sheet is counted at a lower bound of 9, not excluded. Exact mod101 elimination cannot reject a true target membership: all minors of U of cost≤8 are <101 by Hadamard. We sum local minima over all six slices for each of the three orientations and take the strongest bound. For (4,4,4) 60 cases already exceed36; three remaining are translates of the fully aligned case. For (4,4,5) and permutations all 24 eliminated. 
For single support-two mixed kernel, choose it as first axis. The other two have aligned zeros H. Both H sheets are proportional by D_x=0, and each must spend all eight entries on SS since T_x is nonzero at eight SS pairs. They are fixed up to a sign. The four outside sheets and signs are exhausted as in the pure-scalar case. No solution meets the three augmented flattening equations (program verify_s3_exceptional_branches.py). It remains to exclude pattern (4,2,2), with canonical kernels x=(0,0,1,-1,1,-1), y=(1,1,0,0,0,0), z=(1,-1,0,0,0,0).


**Coordinate check on the mixed normal form.** The determinantal description can be verified without an orientation convention. For each of the two values of $`d`$, let $`A,B`$ be the functions $`f`$ with $`h=(1,0,-1),(0,1,-1)`$ respectively, and let $`Jf(g)=\mathrm{sgn}(g)f(g^{-1})`$. In the integral group algebra the stated pure $`x`$ satisfies $`xA=xB=(JA)x=(JB)x=0`$, $`A(JA)=B(JB)=0`$ and $`A(JB)=-B(JA)=\pm3x`$ (minus for $`d=0`$). This is 6-entry convolution in each case. The functions $`A,B`$ are linearly independent since the corresponding triples are. They span the two-dimensional right matrix annihilator of $`x`$; $`JA,JB`$ span the analogous left annihilator. The matrix zero-product condition consequently says the two coefficient pairs are proportional, yielding the shared $`h`$. Adding the two separate scalar characters gives the displayed expressions for $`y,z`$. Allowed relabelings are the independent three vertex changes $`g_i\mapsto a_i^{-1}g_i a_{i+1}`$ (cyclic subscripts), rotations, inversion with order reversal, and simultaneous sign twist. Thus no non-isometric change of basis has been used with the integer budget. The finite orbit identifications are also reproducible with `verify_s3_orbits.py`.

## 6. The last orbit and compatible lifts

It remains to exclude the following three primitive vectors in lexicographic order:

```math
x=(0,0,1,-1,1,-1),\qquad y=(1,1,0,0,0,0),\qquad z=(1,-1,0,0,0,0).
```

Scalings do not matter (the lift of a scaled kernel scales with it). Choose lifts $`D_\alpha=T_x,D_\beta=T_y,D_\gamma=T_z`$; each may be changed by a multiple of its own kernel. Their entries may be taken rational with denominators prime to 151: solve each rational system on any full-rank minor of its unfolding. Rank is at most five; every nonzero $`j`$-minor of an unfolding has absolute value at most $`(36/j)^{j/2}<151`$, $`1\le j\le5`$, by Hadamard's inequality on singular values. Any consistent linear system over $`\mathbb Q_2`$ with rational coefficients and rational targets has a rational solution. Additional gauge changes below use only division by two. Finite-field testing modulo 151 is therefore a necessary test, not an assumption about factoring a CP tensor over a finite field.

Pairwise contraction forces $`x\beta=\alpha y`$, $`y\gamma=\beta z`$, $`z\alpha=\gamma x`$. Solving these linear equations in the group basis and using the three kernel freedoms gives the following normal form, where $`a,b,t,r,p`$ are scalars, $`L=(a+b)/2`$, $`V=(a-b)/2`$:

```math
\begin{split}
 \alpha&=(a,b,-b/2,-a/2,-a/2,-b/2),\\
 \beta&=(0,0,L+p-r-t,L+p,p-r-t,p),\\
 \gamma&=(0,0,V-r,r,-V-t,t).
\end{split}
```

For a direct way to reproduce this row-reduction, set $`W_v[j,k]=v((jk)^{-1})`$. Stack the six-vector equations $`W_x^t\beta-W_y\alpha=0`$, $`W_y^t\gamma-W_z\beta=0`$, $`W_z^t\alpha-W_x\gamma=0`$; add gauges $`\beta_0=\gamma_0=0`$ and choose $`\alpha_3=\alpha_4`$ (the $`x`$ direction has a nonzero difference of two there). Substitution gives the displayed five-parameter solution; ordinary Gaussian elimination gives rank 13 for the constrained system.

At least 12 of the 24 required first-direction fibers have a single unit entry: 24 occupied fibers versus budget 36, and the same count with cost rather than support excludes a coefficient of size two in a unit-cost fiber. More explicitly, the number of fibers of squared cost one is at least $`2\cdot24-36=12`$. In such a fiber $`d\in\mathbb Z^6`$, $`x\cdot d=0`$ forces its nonzero coordinate into $`H`$, and $`\alpha\cdot d=\pm1`$ forces $`a=\pm1`$ or $`b=\pm1`$. In any fiber,

```math
(2d_0-d_3-d_4)a+(2d_1-d_2-d_5)b=2T_x(j,k).
```

A nonzero-target fiber has cost at most $`36-23=13`$; a zero-target fiber at most 12. Both absolute integer coefficients are thus at most 9 by Cauchy–Schwarz. Fix the unit parameter. If the other coefficient is nonzero on at least one fiber, its value belongs to the finite list obtained from this equation for integral coefficients in $`[-9,9]`$ and right side $`0,\pm2`$. If its coefficients are identically zero, that parameter can be set to zero without changing $`D_\alpha`$. Either way there are only 544 normalized rational pairs to test.

For a fixed second-axis index $`j`$, write $`U[k,i]=D[i,j,k]`$. The local tests of §5 apply, now with the exact constraint $`U\alpha=T_x(j,\cdot)`$, not merely target membership. The target from $`T_z`$ may also be required to be in the span of the rows with $`k\notin H`$, since $`\gamma`$ is zero on $`H`$. Exhaustive signed-integer local costs up to eight, with a conservative nine when no sheet is found, leave exactly

```math
(1,-1),\ (-1,1),\ (1,1),\ (-1,-1),\ (1,3),\ (3,1),\ (-1,-3),\ (-3,-1).
```

The other pairs' conservative lower bounds already exceed 36. See `verify_s3_422_lifts.cjs`. For $`(1,3)`$ and $`(3,1)`$ the six lower costs are $`(8,8,5,5,5,5)`$, so each must be attained. Each of the four outside sheets admits precisely two possibilities after the restricted row-space test. None of the sixteen combinations even covers all twelve required entries of $`T_y`$; the two inside sheets cannot assist, since $`\beta`$ vanishes on $`H`$. Overall sign reversal of $`D`$ and the three lifts preserves all necessary conditions including the rank tests. This disposes of the two negative counterparts. Finally the integral isometry $`v(g)\mapsto\mathrm{sgn}(g)v(g^{-1})`$ on each leg followed by exchange of legs two and three preserves $`T`$. It restores $`y,z`$ and translates $`x`$ to $`-x`$. Renormalizing the first kernel back to $`x`$ takes $`(a,b)`$ to $`(-a,b)`$. Thus only $`(1,-1)`$ remains.

## 7. Exhaustion and contradiction for the last pair

For transparency we describe the remaining executable proof, `verify_s3_422_opposite.cjs`. Put $`a=1,b=-1`$. Gauge gives $`\beta_S=(u,v,u,v)`$ and $`\gamma_S=(1-r,r,-1-t,t)`$ with $`r+t=v-u`$. A fiber $`d=D[:,j,k]`$ obeys $`x\cdot d=0`$ and

```math
(2d_0-d_3-d_4)-(2d_1-d_2-d_5)=2 T_x(j,k).
```

Use the two supports $`H,S`$ in each of $`j,k`$. The central $`S\times S`$ sector has sixteen fibers $`d`$, each a six-vector. The $`H\times S`$ and $`S\times H`$ strips have duplicated fibers up to sign since $`D_y=D_z=0`$; each strip has four distinct nonzero-target fibers, hence contributes at least $`2\cdot4=8`$. The central sector therefore has energy at most 20. Within this sector, in each of the four columns indexed by $`k\in S`$, the constraints given by $`\beta_S`$ and the fixed $`T_y`$ imply cost at least four. The script exhaustively checks that no column of cost at most three meets these constraints. A single column can thus cost no more than $`20-3\cdot4=8`$, exactly the bound used for enumerating integer columns.

The program combines four such columns, testing the two lift contractions, with the coupling $`r+t=v-u`$. For each column it generates all integer fibers under the energy cap using the fixed $`x,\alpha`$ equations. For given $`(u,v)\in\mathbb F_{151}^2`$, its constraints are linear; the code groups parameter values admitting the same column lists only to avoid repeated loops. Row constraints from $`\gamma`$ are checked by elimination in at most two unknowns, followed by testing consistency in the current parameter class. The constant tables in the code are the requisite cyclic $`W_x,W_y,W_z`$ above restricted to the indicated rows and columns. Exactly 37,390,784 central candidates (including possible parameter-class repetitions) are inspected. The surviving candidates, grouped by squared cost 18, 19 and 20, have counts 1,184, 1,536 and 19,712. No admitted central core has smaller energy. Consequently the unreplicated cost of either remaining strip is at most five, as the other strip costs at least four. Individual strip fibers therefore cost at most two, because its three companions each cost at least one. The enumeration under these caps gives 915,456 completed core/strip candidates. Their energies are 34 (37,888), 35 (49,152), and 36 (828,416). The as-yet unfilled $`H\times H`$ corner is necessarily zero: any nonzero corner fiber would be repeated four times up to sign, exceeding the remaining budget.

It remains to rule out border rank five for each residual. Restrict to the five coordinates $`0,1,2,3,4`$ in the first leg and $`0,2,3,4,5`$ in each of the other two. For each such $`5^3`$ tensor take three matrices of slices along the first axis with respective coefficients $`(1,2,-1,3,-2)`$, $`(3,-2,4,1,2)`$, $`(2,1,3,-1,5)`$. For slices $`A,B,C`$ form the block matrix

```math
K=\begin{pmatrix}0&C&-B\\-C&0&A\\B&-A&0\end{pmatrix}.
```

Every rank-one tensor contributes rank at most two (the Kronecker product of a three-dimensional skew matrix and a rank-one matrix). Hence a CP rank-five tensor, and by continuity a border-rank-five tensor, gives $`\mathrm{rank}K\le10`$. In every one of the 915,456 cases, exact elimination modulo 101 finds at least eleven pivots. A nonzero minor modulo 101 is nonzero over $`\mathbb Q`$, contradicting border rank at most five. This completes the lower bound: no unbounded sequence of admissible precisions can have rank at most five. Together with the uniform construction this proves the theorem.

## Reproducibility and limits

**Contributions.** JA20261201 selected the problem and directed the research. GPT developed and checked the arguments and drafted the manuscript.

All branch enumerations are finite. The Python certificates require Python 3 and NumPy; the JavaScript certificates use Node.js without third-party packages. The [replication bundle](S3-Rank-Reproduction.zip) contains these files, a run script, and SHA-256 checksums. The proofs use integral inputs, exact enumeration, or modular elimination with explicit one-way implications. Some Python scripts define unused floating-point helper functions, but none is invoked as a rejection criterion. Separate arithmetic audits reran the enumerations; this is not a proof-assistant certification. No independent peer review or priority is claimed.

| Certificate | Purpose |
|---|---|
| `verify_s3_pure_kernels.py` | 4,096 support/sign cases, final mod-101 test in the three-pure-matrix branch |
| `verify_s3_exceptional_branches.py` | pure scalar, aligned all-four, and one support-two branches |
| `verify_s3_local_costs.cjs` | 96 exceptional triples; conservative sheet costs |
| `verify_s3_orbits.py` | independent group orbit checks of the remaining triples |
| `verify_s3_422_lifts.cjs` | lift pairs 544 → 8; the unequal size-one/size-three cases |
| `verify_s3_422_opposite.cjs` | full central/core/strip enumeration, final 915,456 modular obstructions |

**References.** [OpenAI, *Arithmetic tensor geometry*](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), model background. [A. Alder and V. Strassen, *On the algorithmic complexity of associative algebras*](https://doi.org/10.1016/0304-3975(81)90070-0), exact-rank comparator. [V. Strassen, *Gaussian elimination is not optimal*](https://doi.org/10.1007/BF02165411), the seven-product algorithm for two-by-two matrices.

