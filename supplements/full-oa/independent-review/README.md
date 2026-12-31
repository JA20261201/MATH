# Full reflection and compact six-pair tensor: second audit

**Result.** For the reflection tensor, the simultaneous three-slot quartic test improves the $q=81$ four-way lower bound from **3341 to 3342**. The all-lifts exclusion at modulus four also passes review. Independently, the compact 36-entry tensor has ordinary and complex border minimum **8** at every modulus $M\ge2$.

These are written arguments with exact, independently implemented finite checks. **Not peer reviewed or end-to-end Lean verified.** No priority claim.

## Definitions and scope

Let $q=3^m$, $m\ge1$, and take all words $(x,y,-x-y,x-y)$ in four copies of $\mathbb F_3^m$. At a word with fourth letter $d=0$, put coefficient 2. At a moved word put $+1$ in its original location and $-1$ with fourth letter $-d$. Write $Z$ for this signed tensor, $r=q(q+1)/2$, $s=q(q-1)/2$, and $X=Z+2QL$ with arbitrary integral $L$. Ranks are complex.

* All $Q\ge2$: $\underline R(X)\ge r+1$, including $Q=2$ (modulus four).
* At zero lift, or for every lift when $Q$ has an odd prime divisor: the stronger inequality below applies. It is **not** asserted for arbitrary lifts at pure powers of two.
* The six three-way ordinary/border ranks and the three balanced matrix ranks equal $r$ **at $Z$**. For arbitrary lifts, the lower bound is relative to the **fixed zero-lift benchmark** $r$, not those lifts’ own regrouped ranks. The four-slot upper bound $r+q(q-1)/6$ is constructed at zero lift. This is one signed congruence class, not optimization over an error ball.

At zero lift and $q\ge9$, dimension alone does not refute budget $r$: the three ordinary pairs give an ordinary triple intersection of dimension $q+\binom q3$ (one diagonal per letter, one alternating line for each set of three distinct letters; the repeated-but-not-pure triples vanish). A mixed triple has dimension $r(q+1)/2$, and the full six-pair intersection has dimension $(q+\binom q3)(q+1)/2$, since every fourth-slot pair requires only membership in the same $(q+1)/2$-dimensional fourth-letter space. Each number is at least $r$. At $Q=1$ the strict all-lifts obstruction is false: the positive swap has rank $r$, not necessarily the minimum; the separate first-modulus result gives $s+1\le\min\le r$ for both ranks and exact minimum 4 for $q=3$.

## Simultaneous quartic inequality

For each integer $k\ge0$ in the zero/odd-prime regime,
$$
 \underline R(X)\le r+k \quad\Longrightarrow\quad
 s\le 7k+5k^2+\max\!\left(0,\binom{k}{3}-3k\right).
$$
We use $\binom j3=0$ when $j<3$.

**One common incidence.** Put $R=r+k$. If $R>q^2$, then $k>s$ and there is nothing to prove. Otherwise generic sums of $R$ products have independent lists of pair-products on **all** of $AB,AC,BC$: each condition is a nonempty open condition (choose distinct coordinate pairs) and the product parameter space is irreducible. The dense open subset maps to a set of the same secant closure, and the complex image is constructible. Approximate the tensor by such sums. On their common triple of pair-product planes consider the quotient by the ideal of the three bilinear annihilators in the ordinary variables $A,B,C$. Evaluation on the $R$ triples annihilates the ideal and has rank $R$ in each multidegree $(2,1,1),(1,2,1),(1,1,2)$. For instance in $(2,1,1)$ interpolate on the independent $AB$ products, then multiply by one linear form on each of $A,C$ nonzero on all the finite factors. Permute the lists for the other degrees.

Take **one** simultaneous Grassmannian limit $F_{AB},F_{AC},F_{BC}$. It contains the actual pair-image columns. Each quotient-dimension lower bound is closed by minors of its multiplication matrix. Their conjunction therefore holds on the *same* limiting triple, not on three potentially incompatible choices. At odd $p\mid Q$, the incidence over $\mathbb Q$ has a number-field point by the weak Nullstellensatz on a nonempty affine chart. At a prime above $p$, intersect its planes with the ambient free lattice over the local DVR. The resulting saturated direct summands preserve dimensions, reduce their annihilators correctly and preserve the vanishing minors for **all three** tests. One need not preserve the originating affine chart or reduce any complex CP decomposition.

**Torus limit and the three overlaps.** Over $\mathbb C$ at zero lift, or over the odd residue algebraic closure, the planes contain all diagonal units and off-diagonal skew units; the baseline rank is $r$ (the singleton weight 2 is invertible). Scale each of $A,B,C$ by $t^{2^i}$ at label $i$, numbering labels $0,\ldots,q-1$. The baseline is invariant. Modulo it, the weights $2^i+2^j$ of unordered distinct pairs are different. Each $k$-plane in the quotient degenerates to a sum of $k$ such weight lines. Use the same torus for all three planes; the three closed dimension conditions survive. Denote the opened sets on $AB,AC,BC$ by $a,b,c$, all of size $k$. Put $I_{ab}=|a\cap b|$ and analogously, $I_\Sigma=I_{ab}+I_{ac}+I_{bc}$.

For degree $(2,1,1)$, sum the local lemma of *FullOA*, §4. Supports of sizes 1 and 2 contribute at most $q+9k+I_{ab}$. Every pair of distinct edges has a unique union of size 3 or 4, so the quadratic terms over those supports sum to
$$
 2\binom{k}{2}+2(k^2-I_{ab})+(k^2-I_{ac})+(k^2-I_{bc}).
$$
The remaining term $T_{ab}$ counts three-edge stars in $a\cap b$. Three edges forming a star uniquely determine its center and four-label support; thus $T_{ab}\le\binom{I_{ab}}3$. Altogether the quotient dimension is at most
$$
 q+8k+5k^2-I_\Sigma+T_{ab}.
$$
Repeating $B$ and $C$ gives the same polynomial and overlap sum with stars $T_{ac}$ and $T_{bc}$, respectively. Since *all* dimensions are at least $R$, their common lower bound uses $\min(T_{ab},T_{ac},T_{bc})$. For $j=\min(I_{ab},I_{ac},I_{bc})$, this minimum is at most $\binom j3$ and $I_\Sigma\ge3j$. Subtract $r+k$ and use $r-q=s$. The remaining correction is at most $\binom j3-3j$ with $0\le j\le k$. Its integer forward differences are $\binom j2-3$, a nondecreasing sequence; the maximum occurs at $0$ or $k$. This proves the inequality.

**Numerical consequence.** At $q=81$, $r=3321$, $s=3240$. At $k=20$ the right side is $140+2000+(1140-60)=3220<3240$. Thus border rank is **at least 3342**; the zero-lift upper bound is still 4401. This does not give the exact rank. The asymptotic lower bound $(3^{1/3}-o(1))q^{2/3}$ on the gap above $r$ is unchanged.

## Independent review at the even moduli

Select one column per two-word block and halve each singleton column. The normalized pivot matrix $H$ is $I\bmod Q$, hence the cuts have rank at least $r$; assuming border rank $\le r$, they equal $r$ and the selected columns span their actual rational pair images. In $\mathbb Z_{(2)}$, every non-singleton column of $H-I$ vanishes modulo 4, because its unnormalized error is a multiple of $2Q$. Singleton errors are even. Non-singleton columns of $H^{-1}-I$ vanish modulo 4 by $H^{-1}-I=H^{-1}(I-H)$. For a paired pivot/nonpivot row the sum of selected rows is zero at baseline, even everywhere, and zero modulo 4 on non-singletons; multiplication by $H^{-1}$ preserves these properties. The exact pair annihilators therefore have the form $R_{ij}^{AB}=a_i b_j+a_j b_i+2g_{ij}^{AB}$, where $\bar g_{ij}^{AB}$ is supported on diagonals, and likewise for $AC,BC$. Independence of these error terms is not needed.

Take $D=2^u>q+2$ and saturate the span of the pair-ideal multiples **inside the fixed multidegree $(D-2,1,1)$**, before reducing modulo two. The resulting quotient is free over the local PID and preserves the rational dimension. The primary swaps in characteristic two identify every two words with the same multiset: any distinct letters can be exchanged across any two lists, and the $A$ letters already commute. They give an ordinary polynomial ring degree piece before imposing extra saturated relations. Identify all lists with $X$; let $G_{ij}$ be the sum of the three reduced corrections, a sum of squares, and set $H_{ij}=X_iX_j+G_{ij}$.

In $R^{AB}_{ij}c_k+R^{AC}_{ij}b_k+R^{BC}_{ij}a_k$, when $k=i$ or $j$ the baseline is twice every distinct placement of the repeated multiset, so division by two gives $X_kH_{ij}=0$ after reduction. For distinct $i,j,k$ subtract the parallel sum with $j,k$ interchanged: the six baseline placements agree, and division by two gives $X_kH_{ij}=X_jH_{ik}$. Multiply these identities **first** by an arbitrary degree-$(D-3)$ word in the $A$ variables: their numerators are then coefficientwise even and in the chosen span, so their halves belong to its saturation.

In the ring modulo those cubics, $X_t^2H_{ij}=0$: if $t\notin\{i,j\}$, use $X_t H_{ij}=X_jH_{it}$ and $X_t H_{it}=0$. Every word of degree $D-2>q$ has a square, so the entire degree-$D$ part of the ideal of $H_{ij}$ vanishes in the reduced saturated quotient. Modulo the quadrics, every pair of variables is a sum of squares (equal variables already give a square). Iterated pairing and Frobenius span degree $D=2^u$ by the $q$ pure powers. Thus the reduced saturated quotient has dimension at most $q$, contradicting the incidence lower bound $r$. The argument neither specializes the original complex decomposition nor assumes the quadratic equations hold geometrically in *all* multidegrees.

## Independent compact-unit theorem

The eight integer products and four unimodular transformations in `unit_smith.py` reconstruct a $3^4$ tensor $U$ with 36 nonzero entries, all $\pm1$. This tensor is **not** asserted to be an OA. Each compact-model pair flattening has seven unit Smith factors and a separately found unit $7$-minor. A fresh search finds seven independent product directions in each rational pair image using integer factors of height at most two. Hence each zero-lift three-way regrouping has ordinary/border rank exactly 7. Saturated integer normals per pair give four triple systems with 18 unit Smith factors in 27 columns, and the full $108\times81$ system with 80 unit Smith factors and $U$ in its kernel. Thus the nullities are $9,9,9,9;1$ over $\mathbb Q$ and every residue field. In addition to the Smith calculation, a **specific** compact 80-minor, stored ordered rows and column 2 omitted (zero-based), has independently computed determinant **$-1$**; this assertion is not inferred merely from a gcd of minors.

For $M\ge2$, choose $p\mid M$. If $\underline R(U+ML)\le7$, the six unit pivots force all six cut ranks to equal seven. Their local images specialize to the corresponding entire pair images of $U\bmod p$. The full stacked system for the lift has rank at least 80 over characteristic zero, since its row space modulo $p$ is the baseline row space. Its full intersection has dimension at most one. At generic sums of seven products with independent pair projections, however, the span of seven *full* products also has dimension seven (use independence in one pair and nonzero complementary factors). A common Grassmannian limit of this 7-plane and the six pair planes, together with closed containment and saturated cut dimensions, gives a 7-plane inside the lifted full intersection. Contradiction. Therefore all lifts have border rank at least 8, while the eight products at $L=0$ attain both the ordinary and border **minima**. Unimodular changes preserve the entire integer congruence class in both directions.

## Reproduction

* `bash replay.sh` reproduces both exact logs, with no downloaded data or binary artifacts. Python 3 and SymPy 1.14.0 were used.
* `quartic_linear.py` (stdlib only) forms actual generator-times-monomial coefficient rows and performs Gaussian elimination over $\mathbb F_3$, independently of the original per-multiset BFS and the parity-DSU implementation. It partitions all 262,665 masks by simultaneous letter relabelings and exchange of the two single slots, checks multiplicities, and reproduces the complete Hilbert-dimension distributions. The rows have the form $e_i+e_j$; by alternating values along edges of their support graph, their nullities are identical in characteristic zero and every characteristic other than two.
* `unit_smith.py` uses exact Smith/Hermite invariants, six product-direction searches and an explicit compact determinant. It imports no code or minor selection from the original verifier.
* Input sources for comparison: the associated `FullOA.md` §§1–4; `OA-Audit.md`; the eight factors and four transformations in `SixPairUnit.lean`. The original branch's Lean checks have their stated finite/algebraic scopes; the geometric and localization arguments here are written proofs.
