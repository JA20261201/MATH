# One deleted codeword and the matched-precision rank threshold of OLS3

**Computer-assisted mathematics; not peer reviewed.** This is a research note and reproducibility record, not a claim of worldwide priority. Exact arithmetic, finite searches, and the scope of Lean checking are distinguished below.

## The results

Let the four indices run through `0,1,2` and set
\[
T_{abcd}=[c=a+b,\ d=a+2b\pmod 3].
\]
For an integer target \(S\), positive integer \(Q\) and nonnegative integer energy budget \(E\), consider all integer tensors \(X=R+QS+Q^2B\) with \(\sum_i R_i^2\le E\). There is no bound on \(B\). Minimize ordinary complex CP rank, or separately complex border CP rank; denote the answers by \(r(S,Q,E)\) and \(\underline r(S,Q,E)\).

1. **Matched dyadic classification.** For \(Q=2^q\) and \(E=9\) both answers are **5 if \(q=1\)** and **6 for every \(q\ge2\)**. The case \(q=2\) is tested separately, not deduced by monotonicity.
2. **Single-deletion sensitivity.** If \(e\) is any one of the nine coordinate tensors making up \(T\), then for \(q\ge2\) and **each** \(5\le E\le9\), both answers for \(T-e\) equal **5**. In particular, deleting one unit of the *target*, holding the residual budget at nine, decreases both minima by exactly one.
3. **A leaner punctured construction.** For every positive even integer \(Q\), not merely powers of two, both minima for \(T-e\) at budget **5** equal five. The upper witness works at every positive integer modulus. In particular the smaller-budget conclusion at the first dyadic level does not use a monotonicity assumption. No punctured lower bound of five at \(Q=2,E=9\) follows from statement 1.
4. **Full-target lower bounds within the first layer.** If \(Q=2\) and \(E\le7\), the full target has no complex border-rank-five approximant. We do not settle the budget eight threshold here.

### The small polynomial behind both upper bounds

Flatten the index as \(27a+9b+3c+d\) and write \(e_i\) for that coordinate tensor. Position 42 is a codeword. In the following table integer vector entries \(2,-2\) are **placeholders for \(t,-t\)**; the first column is an ordinary, fixed weight. The weighted sum of the five displayed outer products is \(2P(t)\).

| weight | first | second | third | fourth |
|---:|---|---|---|---|
| −1 | (1,2,−1) | (1,2,1) | (0,1,2) | (2,−1,0) |
| 1 | (1,−2,1) | (1,2,−1) | (0,1,2) | (−2,−1,0) |
| 2 | (1,2,0) | (0,−2,1) | (1,0,0) | (0,0,1) |
| 2 | (0,0,1) | (1,2,0) | (1,1,2) | (2,1,1) |
| 2 | (1,0,−1) | (1,2,0) | (1,1,0) | (2,0,1) |

The exact expansion is
\[
  P(t)=D_0+t(T-e_{42})+t^2D_2+t^3D_3,
\]
where \(D_0=e_2+e_5+e_{20}+e_{22}+e_{55}\),
\(D_2=-e_6+e_9+e_{34}-e_{38}+e_{40}-e_{48}+e_{60}+e_{71}+e_{78}\),
and \(D_3=-e_{15}+e_{43}-e_{51}+e_{69}\).
The identity is checkable by ordinary multiplication. The Python verifier checks every coordinate at five distinct integers, sufficient because the degree is at most four. The Lean module independently checks all \(81\cdot5\) integer polynomial coefficients and all 81 specialized equations at two.

Thus \(P(Q)\) has rank at most five for \(T-e_{42}\) with energy five. Translation by a codeword preserves \(T\) and moves the puncture to any codeword. At \(Q=2\) take the *full* target and use \(R=D_0-2e_{42}\), of energy \(5+4=9\), and \(B=D_2+2D_3\). This lift has 13 nonzero entries of absolute value at most two. Each of its three balanced flattenings has rank five over the rationals. This last check gives a lower bound **for that witness only**; the global lower bound is separate.

For the upper bound of six at any \(Q\), permute \(d\mapsto-d\) in the last slot. In the last three spaces put \(x,y,z\) for the three coordinate vectors, \(u=z+x\), \(s=x+Qz\), and \(C(v,w,h)=vwh+whv+hvw\), where juxtaposition is outer product. Take slices
\[
 (F,H-QF,Q(F-H)),\qquad
 F=C(x-Q(u+y),u,y-Qz)+Q(y+u)^3,\quad
 H=(1+Q)C(s,s,y)+Q^2y^3.
\]
Here \(F\) is a sum of four products and \(H=(1+Q)((s+by)^3-(s-by)^3)/(2b)\) with \(b=Q/\sqrt{1+Q}\). Attaching the common first-factor vectors gives six fourfold products. The slices are integral polynomials. Their constant coefficient has nine ones and their linear coefficient is exactly the original \(T\) after undoing the coordinate permutation; the included Python verifier checks both on all 81 entries. This upper bound is prior work, not new here.

## A self-contained finite lower-bound route for the full target

**Necessary cuts.** Relabel the row pair and the complementary column pair by the unique codewords with those coordinates. Each of the three balanced cuts of \(X\) has the form \(Y=M+QI+Q^2C\), with \(M\) the similarly ordered cut of \(R\). Cut rank at most five is necessary even on the Zariski closure of the locus of rank-five tensors, since it is given by minors. Let \(d=\mathrm{rank}_{\mathbb Q}M\). Since \(I+QC\) is invertible over \(\mathbb Z_{(2)}\) for even \(Q\), \(d\ge4\).

Put a bar for reduction mod two. The saturated image of \(M\), the reduction of the intersection of its rational image with the local lattice, has dimension \(d\). Primitive kernel vectors of \(Y\) reduce to an at least four-dimensional subspace. This subspace lies both in \(\ker\bar M\) and in the saturated image: \(Mv/Q=-(I+QC)v\). Consequently \(\operatorname{rank}_2\bar M^2\le d-4\), and \(\operatorname{rank}_2\bar M\le5\). Also \(d\le6\): if \(d\ge7\), every 7-minor would be a multiple of four because at most five Smith factors are odd, whereas the Frobenius–Hadamard bound \((9/7)^{7/2}<4\) precludes even one such nonzero minor. The structural rank, i.e. the largest matching size in the bipartite graph of nonzeros, is at least \(d\).

Thus a necessary screen per cut, *without any fixed-cut pivot assumptions*, is
\[
  \operatorname{rank}_2\bar M\le5,\quad
  \operatorname{rank}_2\bar M^2\le2,\quad
  \operatorname{matching}(\mathrm{supp}(M))\ge4+\operatorname{rank}_2\bar M^2.
\]
This rules out support size below four. Energy nine allows only unit entries, or a single entry of magnitude two with at most five others; two twos with at least four nonzero cells cost at least ten. The sign of an even entry is irrelevant for the binary screens, but both signs are subsequently tested.

**Exhaustive support generation.** The 432 elements of \(\operatorname{AGL}(2,3)\) acting on the codeword coordinates permute the four projective linear forms \(a,b,a+b,a+2b\) up to independent coordinate relabelings. They preserve the target, all energies, and both tensor ranks. The code verifies the 432 distinct target-preserving permutations. To obtain orbit representatives, write each support as a strictly decreasing list of flat indices and choose its lexicographic maximum. Every prefix of a maximizing list is itself maximal among its translates: a strictly larger translated prefix would make the full sorted translated list larger. Thus it suffices to extend only canonical prefixes to size six; all their extensions of sizes seven through nine are tested, with a final canonicality check on surviving supports. Distinct choices of which cell has magnitude two may be repeated under a stabilizer, but none are dropped. The scan visits **1,273,400,906** nine-cell completions of six-cell prefixes, obtaining **9,157** weighted support records across all sizes. Exhausting the sign choices gives **1,460,192** inputs.

**Pencil valid on the secant closure.** Choose any omitted slot; denote the three remaining three-dimensional spaces by \(U,V,W\), and \(H=U\otimes V\otimes W\). For each of the three pairs let \(F_i\) be the balanced flattening onto that pair tensored with the identity of the remaining space, regrouping the result into \(H\). Form the differences of successive maps on the external direct sum, \(K(X):(u,v,w)\mapsto(F_1u-F_2v,F_2v-F_3w)\). This \(54\times81\) linear pencil has integer coefficients. For a nonzero simple tensor each image of \(F_i\) has dimension three, and the triple product of its vectors in \(H\) belongs to all three. The difference map on the nine-dimensional external sum of the images therefore has a kernel of dimension at least one. Hence \(\operatorname{rank}K\le8\) on simple tensors and \(\le40\) for rank at most five, also for border rank at most five by vanishing of the 41-minors.

**Layers one and two.** For \(Q=2,4\), test the number of nonzero Smith pivots of every cut \(M+QI\) modulo \(Q^2\). For a rational-rank-\(r\) integer lift it is at most \(r\), by integral Smith form and reduction. The same holds with the pencil in place of a cut. The unknown \(Q^2B\) does not occur in these tests. No signed input has pivot counts at most four in all three cuts at \(Q=2\); at energy at most seven the 7,184 inputs then meeting the rank-five cut gate all fail the first pencil. For \(Q=4\), all 95,872 survivors of the cut gate fail at least one of three successive choices of omitted slot (95,872, 464, 16, 0). Thus at this level the lower bound is six without using any shared-lift equations.

**All larger dyadic levels.** Let \(h=\operatorname{rank}_{\mathbb Q}(\ker M\to\operatorname{coker}M)\) for the map induced by the identity. An invertible \(d\)-minor of \(M\) and the Schur complement (or equivalent basis changes) show that some \((d+h)\)-minor of \(M+tI\) has first nonzero coefficient \(a\) at degree \(h\). Basis changes only mix minors, so one exists in original coordinates. In expanding that coefficient, the identity selects common row/column indices; the remaining \(d\)-minors have mutually distinct row sets and mutually distinct column sets. Because \(\wedge^d M\) has rank one, Cauchy–Schwarz bounds the sum of their absolute values by \(\|\wedge^d M\|_F\le(9/d)^{d/2}<6\). Fewer than \(h\) non-\(M\) columns never suffice for a nonzero determinant. At \(t=Q\) any term involving a column of \(Q^2C\) thus has degree at least \(h+1\); the determinant is nonzero if \(Q\ge8\). Therefore \(d+h\le5\), i.e. \(\dim(\ker M\cap\operatorname{im}M)\ge4\). Since \(4\le d\le5\), this is exactly four and \(d-\operatorname{rank}M^2=4\). This gate leaves 201,588 inputs **after** identifying overall signs. The identified tests at this stage are sign-invariant; the original feasible tensor ball need not be.

For each such input set \(A=K(R), L=K(T)\). Let \(s=\mathrm{rank}_{\mathbb Q}A\). The computations recover its Smith exponents at 2, with largest exponent \(v\le2\), and \(t\), the binary rank of \(L\) from the reduction of the *saturated* right kernel to the quotient by the reduction of the *saturated* image. Left annihilators and right nullvectors are used in the calculation. For every \(q>v\), \(\operatorname{rank}(A+2^qL+2^{2q}K(B))\ge s+t\). Indeed put \(A\) in local Smith coordinates with nonzero entries \(2^{v_i}\) up to units and a zero trailing block. Choose a \(t\)-minor of the lower-right derivative block invertible mod two. Divide the first \(s\) rows of the selected minor by \(2^{v_i}\) and the remaining rows by \(2^q\): the reduction is block lower triangular with invertible diagonal blocks. This is independent of the lift.

The matrix code uses exact reduction modulo \(2^{30}\). This detects *every* nonzero Smith factor: \(\|A\|_F^2=12\|R\|_F^2\le108\), and \(108^k<2^{60}k^k\) for \(1\le k\le54\), so every nonzero minor has absolute value less than \(2^{30}\). To justify the kernel reductions, lift the recorded row/column operations to the local ring. The trailing/off-diagonal blocks are divisible by \(2^{30}\); elimination across the leading block loses at most \(v\le2\) bits. The resulting elimination operations on the trailing left/right bases are the identity modulo two, and the rational trailing Schur complement is **exactly** zero since the rational rank is \(s\). Hence the binary bases computed this way span the reductions of the exact saturated kernels. The computation uses only three omitted slots: the surviving counts are **201,588 → 704 → 16 → 0**, with the smallest excluding bound \(s+t=41>40\). The test is unchanged if \(R\) is replaced by \(-R\). This proves the uniform high-precision bound.

**Additional modulus scope.** The six-rank result at energy nine extends to every positive integer modulus divisible by four. For \(Q=4u\) with \(u\) odd, modulo 16 the target coefficient is either \(4\) or \(-4\). In the second case negate the entire tensor, which replaces the residual by its negative; the \(Q=4\) scan includes both signs. All unknown \(Q^2\) terms vanish modulo 16. For \(8\mid Q\), the absolute-coefficient cut bound already applies to the actual integer \(Q\); in the local pencil proof one divides the trailing rows by \(Q\), and each leading \(2^{v_i}\) divides \(Q\) with even quotient. Thus the same uniform certificate applies. The punctured sensitivity at budgets five through nine follows for this enlarged family by the same rank-one completion. No general classification for odd moduli or moduli twice an odd number follows from this step.

An independent route via the [earlier frozen cut sieve](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/OLS3-Exact-Rank.md) keeps 1,392 signed records at \(Q=4\) and 696 up to sign beyond it after common constraints. Their independently computed pencil bounds are all 42. It is not necessary to assume that the old argument about actual decompositions extends to secant closure. The direct three-pencil route above does not use that argument or its candidate lists.

## Why the puncture costs exactly one rank

For \(Q=2^q, q\ge2,E\le9\), if a punctured approximant had border rank at most four, adding \(Qe\) would give a full-target approximant with the same residual and lift and border rank at most five. Border rank is subadditive with an actual rank-one summand (translate a convergent decomposition, or use Zariski continuity of translation). This contradicts the full-target classification. Thus the polynomial upper construction is optimal whenever \(5\le E\le9\) in that range.

For **arbitrary even** \(Q\), take \(E=5\) and move the puncture to the origin. Its cut is the diagonal projection \(P=\mathrm{diag}(0,1,\ldots,1)\). Suppose every balanced cut \(M+QP+Q^2C\) has rank at most four. The eight-unit minor of \(P+QC\) is odd, so \(d=\mathrm{rank}M\ge4\). With energy five, a magnitude-two cell would leave at most one other occupied position; this cannot have rank four. All entries are consequently units, with four or five occupied cells. A nonzero even \(d\)-minor would need two distinct perfect matchings in its support, using at least \(d+2\ge6\) cells. Thus \(d=\operatorname{rank}_2\bar M=4\), since the full cut modulo two has rank at most four.

In unit Smith coordinates for \(M\), the first-layer lemma above (with \(L=P\)) now requires \(P\ker\bar M\subseteq\operatorname{im}\bar M\) over \(\mathbb F_2\). The kernel has dimension five, the image four, and \(P\) kills only the origin coordinate. Equality of these dimensions forces that coordinate into the kernel and \(P\ker\bar M=\operatorname{im}\bar M\). Thus row and column zero vanish, and on the remaining eight labels the binary matrix has rank four and square zero: \(P\ker\bar M\) is contained in \(\ker\bar M\) since it subtracts only multiples of the kernel vector at zero. Across all cuts, no residual cell can match the origin in two slots. There are 48 allowed positions. The complete sign-free enumeration of their 194,580 four-subsets and 1,712,304 five-subsets gives successive cut survivor counts
\[
4:\quad 194580\to456\to14\to0,\qquad
5:\quad 1712304\to4608\to168\to0.
\]
The stand-alone C++ enumeration tests every subset; an independent Python implementation generates supports from four disjoint arcs in the first cut and obtains the same survivor counts. To see coverage of the latter, in dimension eight let the four-dimensional binary image equal the kernel. Choose four coordinates \(J\) where projection from that image is bijective. Every input can be modified by a kernel vector to vanish on \(J\), so the submatrix on rows \(J\) and columns \(J^c\) has rank four. Its determinant gives a disjoint matching. No graph-realizability or rank sufficiency is assumed. This completes the punctured lower bound.

## Reproduction, baseline and novelty

The included `reproduce.sh` regenerates the broad full-target support census, compiler-checks the exact inequalities used in the size bound, and repeats the two punctured enumerations. It needs only Bash, GNU C++17 with OpenMP, and Python 3.9+. The module-only `leanchecker -v OLS3MatchedFive` independently replayed the seven new declarations and returned zero. The included input lists are *not required*. The repository's strict kernel configuration for the optional Lean file is Lean 4.37.1. Its seven declarations check only the finite five-term witness, energy, lift bound and polynomial coefficients. The scope does **not** include the complete support census, the Smith/saturated-kernel argument, the punctured lower bound, or an abstract equivalence with tensor rank in Mathlib.

The [December 22 OLS3 note](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/OLS3-Exact-Rank.md) already gave ordinary rank six for \(q\ge3\), and the six-term construction at all levels; it left levels one and two unresolved. The [public OA study](https://hexagonmath.org/2612.07876v2) addresses different error grids; its comparison with Wu–Peng distinguishes asymptotic conversion/fidelity on the same code from this fixed finite CP minimum. The common-image point of view has clear geometric precedents, notably [Buczyńska–Buczyński](https://arxiv.org/abs/1910.01944) and [Jelisiejew–Landsberg–Pal](https://arxiv.org/abs/2205.05713). Linear flattening bounds themselves are classical. The specific contribution relative to the earlier project note is the explicit five-term punctured family, closure of the two low levels, extension of the global lower bound to complex border rank, and exact single-codeword sensitivity. A targeted public search did not identify this same complete threshold result outside the project. This does not prove worldwide priority, and there is no claim to have invented the tensor, linear flattenings, or border apolarity.

**中文摘要。** 在固定 \(3^4\) 张量、整数残差平方和至多 9、二次整数修正不限大小的同一模型下，普通复秩与复边界秩的最小值均为：第一档 5，第二档及以上恒为 6。关键并非只凑出一组数字：删去任意一个目标非零格，存在对任意整数模数都有效的五项多项式构造，残差能量仅 5；在第二档及以上，将残差预算保持在 9，两种最小秩都恰好从 6 降到 5。对删格且预算恰为 5 的模型，任意正偶数模数也都恰为 5。原模型中的 5 是在 \(Q=2\) 时把缺格的两单位费用计入残差后实现的。下界是精确整数运算辅助的数学证明，不把枚举、Lean 子证书或 AI 核查称为同行评审。
