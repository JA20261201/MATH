# Independent audit of the four-bit OLS3 cut theorem and an exact single-cut precision boundary
## 独立复核与加强：Q=8 是二倍目标张量在 8 的整数倍格距下唯一出现二切代价优势的情形

**Scope and status.** The written proof and finite certificate in the companion `Four-Bit-OLS3.md` were recovered from a prior interrupted research task. This packet independently checks them and gives a further theorem from the verified list of fourteen mod-16 first-cut supports. Written proof plus exact finite certificates; not end-to-end Lean or peer reviewed, and no worldwide priority claim.

Let `T[i,j,k,l]=[k=i+j,l=2i+j]` over F₃, with `X=dT+R+dQB`, integral R and B, and cost `E=ΣR²`. A balanced cut is one of 01|23, 02|13, 03|12.

### 1. Verified and strengthened results

For every integer `d,Q≥2` with `v₂(d)=1, 8|Q`, all three cut ranks ≤6 force `E≥12`. This also excludes ordinary complex CP rank or complex border CP rank ≤6 at every smaller cost. At `d=2`, equality is attained by deleting three codewords.

**Further theorem.** Under the same valuation hypothesis, if either `16|Q` or there is an odd prime `p|Q` with `p∤d`, imposing even **one** balanced cut rank ≤6 forces `E≥12`. At `d=2` these alternatives cover all integer multiples of 8 except Q=8. Consequently, at every integer Q divisible by 8:

| Q | Minimum cost, any one balanced cut ≤6 | Minimum cost, any prescribed pair ≤6 | Minimum cost, all three cuts ≤6 | Minimum cost, ordinary or border CP rank ≤6 |
|:---|---:|---:|---:|---:|
| 8 | 10 | 10 | 12 | 12 |
| other multiples of 8 | 12 | 12 | 12 | 12 |

These are minima over a single tensor with a common correction, not different lifts per cut. This table only concerns d=2 and does not make claims on Q=4, odd Q, or unrestricted ranks.

### 2. Independent audit details

**Transfer modulo 16.** Each balanced cut is a permutation matrix on the nine target codewords, so relabeling rows and columns as codewords makes T the identity in all cuts. An integer matrix of rational rank at most six has at most six nonzero Smith invariant factors. Reducing unimodular Smith transformations modulo any modulus preserves the number of nonzero finite-ring invariant factors; conversely, for an integral representative one can zero the diagonal Smith entries divisible by the modulus and conjugate back to obtain a minimum-rank integer lift. Thus modulo 16 the possible rank loss is additive on diagonal support-components. The original arbitrary B need not preserve those components. As `16|dQ`, every lift satisfying the true rank bound satisfies this weaker necessary modular bound. The four possibilities for d mod 16 are ±2 and ±6. Negating the whole tensor preserves rank and absolute residual support.

**Contact filter.** Let a component have n vertices, local loss k, and t signed unit contacts (count repeated contacts for magnitude two). A minimum-rank integer mod-16 lift can be written d₀N+USVᵀ, d₀∈{2,6}, N=I+(16/d₀)Z. Work locally at 2, so N is invertible and N−I is divisible by 8. Put C=VᵀUS and H=d₀I+Vᵀ(N⁻¹−I)US. Then H/d₀≡I mod 2. The nullities of d₀N+USVᵀ and H+C agree: kernel maps are Vᵀ and −N⁻¹US/d₀. Write O for labels appearing both as row- and column-contacts. The C matrix resolves into |O| disjoint unit-valued rank-one blocks, so rank(C)=rank₂(C)=h:=|O|. Since H is invertible and (C+H)≡C mod2, k≤h≤t−k. In particular E≥t≥2k.

With L=−H⁻¹C, ker(I−L) has dimension k and lies in im L of dimension h, whence rank(L²−L)≤h−k. Multiplication by d₀H gives the integral matrix C(d₀H⁻¹)C+d₀C, congruent to C² mod2; selecting one left/right contact for each common label recovers the O×O residual block up to signed coordinates. This proves rank₂(G[O,O])≤h−k. Also rank₂(G)≤n−k from the lift. The integer energy≤11 and t≥6 exclude magnitude≥3, so it suffices to enumerate units and doubles, at most two doubles. This derivation justifies each filter; it is not an empirical loss bound.

**Connected support completeness.** Every connected underlying simple graph is obtainable by adding edges to a spanning tree, and every unlabeled tree by iteratively adding one leaf. The source canonical key encodes all edges and exhausts the tied vertex-incidence classes. Our separate bit-mask canonical generator counts automorphisms of every generated simple graph and sums n!/|Aut|. For every one of the 37 (n,m) pairs (n≤9,m≤11) its labeled count equals the independent recurrence

    c(n,m) = binom(n(n−1)/2,m)
             − Σ_(1≤k<n) binom(n−1,k−1) Σ_j c(k,j) binom((n−k)(n−k−1)/2,m−j).

The recurrence separates the component containing vertex 0 in a labeled graph. Exact matching with this independent total and deduplication checks coverage of the simple graphs. [connected.log](connected.log) records the counts.

We then independently enumerated every single/bidirectional arrow choice, loop subset and magnitude assignment, with a slightly stronger positive-component retention threshold `max(1, 3−floor((11−E)/2), 3−(9−n))`. The last two terms hold because other components have both limited energy and limited remaining vertices. The new implementation uses independent column-pivot GF(2) elimination, a BFS sign-normalizing spanning tree, and a minimum-2-valuation Schur pivot over Z/16 rather than the source's repeated whole-active-block division. Sign normalization is only via simultaneous row/column diagonal sign conjugation, and every independent non-tree sign is searched. Every eligible positive component matches the original records exactly. The n=9 case returned no loss-three component within budget. See [directed.log](directed.log). The extra independently scanned 8,818 listed component records have correct maximum (capped at three) losses by **all** signs without normalization. In the independent multiset assembly, every positive-gain combination reaching loss three either uses every label or exhausts the budget. Hence zero-gain components cannot add omitted candidates. Canonicalization confirms all fourteen exact assembled supports agree with the source list, not just counts; [components.log](components.log).

**Independent cross-cut check.** Expand every one of 9! simultaneous labelings of each of the fourteen shapes into paired 81-bit masks (one support mask and one double-entry mask). Compared with the earlier encoded-edge key, this is a distinct exact encoding. The cut maps are obtained directly from affine formulas. When rows and columns are labeled by x=(i,j) and y=(r,s) in cut 01|23, set k=r+s, l=2r+s in F₃. Then cut 02|13 has labels (i,k−i),(2(l−j),j); cut 03|12 has labels (i,l−2i),(k−j,j). The independent full enumeration again gives:

| d₀ | Cost | Labeled shapes | Also pass cut 2 | Also pass cut 3 | Also pass both |
|---:|---:|---:|---:|---:|---:|
|2|10|181,440|828|828|0|
|2|11|3,432,240|8,784|8,784|0|
|6|11|45,360|0|0|0|

See [crosscheck.log](crosscheck.log). This proves impossibility at cost≤11 even when the signings and lifts are allowed to vary independently per cut.

**Common correction witness.** On d=2,Q=8 use physical R=1 on {4,15,20,41,52,64}, R₇₅=−2, B=1 on {27,62}; other entries zero. Index cells by 27i+9j+3k+l, zero based. In each of the first two cuts the group-labeled matrix is the direct sum of a zero singleton and two 4×4 matrices of diagonal 2, three directed path entries of value 1, and one closing entry of value 16. A cyclic permutation of the four labels makes each block the same matrix, whose determinant is 2⁴−16=0 and principal 3-minor is 2³. Thus both cut ranks are exactly six. In the third cut independent exact elimination gives rank eight with a nonzero 8-minor of absolute determinant 1296. The recorded pivot minors are 64,64,1296. The GL₂(F₃) action on the four distinct projective coordinate lines has image all S₄ (24 distinct actions), inducing all six permutations of the three cuts. This proves the upper bound for every prescribed pair. The deletion witness establishes energy 12 and actual ordinary/complex-border rank six (via cut lower bounds). [witness.log](witness.log).

### 3. Proof of the further theorem

This is a short structural consequence of the **complete** mod-16 list, not an assumption about optimality on other moduli.

Suppose E≤11 and a single cut has rank≤6. By the previous theorem its unsigned support must occur on one of the fourteen shapes (under simultaneous relabeling). Split each shape into its connected components, including unused labels as singleton vertices. Inspection/finite exact extraction yields only the following three kinds:

- A directed acyclic graph **without loops**, of size n. It has a topological vertex order giving a triangular dI+G with every diagonal d. Its determinant is dⁿ, independent of signs or magnitudes. For v₂(d)=1, the sum of 2-adic Smith valuations is n, so at most floor(n/5) invariant factors vanish modulo 32. At every odd prime p not dividing d it has full rank.
- A singleton with a loop. Rank loss is at most one in every residue field/ring.
- A two-vertex block with an off-diagonal unit contact. Its unit pivot guarantees rank at least one modulo 32 and modulo every odd prime, hence loss at most one.

For each of the fourteen shapes, sum these losses. At mod32 the sum is at most two; at every odd prime not dividing d it is also at most two. This is recorded and mechanically checked without any sign or prime enumeration by [odd_prime.py](odd_prime.py) and [odd_prime.log](odd_prime.log). It applies in every signing. For example, the six eight-vertex tree shapes have at most floor(8/5)=1 loss modulo32, plus the remaining loop singleton's at-most-one loss. The length-three path component has four vertices, so its entire valuation budget is four and it cannot produce even a single invariant factor divisible by32. Two loop singleton losses are insufficient for the form containing one such path.

If 16|Q, reduction modulo 32 is legitimate because 32|dQ. Additivity of generator count across disconnected blocks gives total at most two lost ranks, contradicting the true rank bound. If an odd p|Q is coprime to d, reduce modulo p; the same argument gives total rank loss at most two. This excludes all costs≤11 under either hypothesis. A second, unnecessary but independently verified check enumerates all signs of the fourteen forms at modulus32 for representatives d=2,6,10,14; no signing survives. [deeper.log](deeper.log).

At d=2,8|Q and Q≠8, either 16|Q or Q contains an odd prime. Thus the single-cut lower bound of 12 extends to all these grids. The three-deletion upper bound is common to all cuts, giving the exact table.

### Scope of evidence

The connected completeness, lists, and cross-cut intersections have finite certificates, with source-based and independent implementations; the transfer and Smith implications, the symmetry action and the further theorem are mathematical arguments. None of these claims are asserted formally verified in Lean. Source literature on matrix-only valuation bounds and path methods (including Yeo and Pullagurla) is adjacent; novelty claims should center the simultaneous-cut problem and explicit common-correction separation, not invention of Smith normal form, sparse path constructions, or all single-cut arithmetic bounds.

**Pencil extension audit (separate work).** The root's relaxation from one globally unimodular slice to a pencil regular modulo each p|Q is sound. Choose a projectively nonzero regular coefficient pair at each prime, CRT these into (a,b) over Z, divide by gcd(a,b), a unit at all p|Q, and complete primitive (a,b) to integral GL₂ by Bézout. Its inverse is integral and preserves congruence classes and tensor ranks. A nonzero homogeneous binary quadratic on F_p has at most two projective roots; P¹(F_p) has p+1≥3, including p=2. The main normal-form criteria therefore apply after this slice-axis change. No extension to an identically singular mod-p pencil is implied.

**Replay.** `sh replay.sh /path/to/verified/Four-Bit-OLS3-source-directory` runs the independent checks against that directory's exact comp and forms files, no network or additional dependencies. The heavy directed scan takes longer than the other checks; it generated every positive candidate as described. Each logged result was actually run. The standalone original theorem has its own separate replay; these checks intentionally reuse its mathematical contact bound but not its implementation.
