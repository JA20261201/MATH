# Ternary OLS3: seven unit residuals are insufficient at any partial prime valuation

**Status.** Independently replayed, 2026-12-30 (UTC+8). Written proof with three exact finite certificates. Not a Lean proof, priority determination or peer review. No upper bound or claim of attainment. Frozen comparison commit: [8746506d](https://github.com/JA20261201/MATH/tree/8746506d010388153fc7d880f8e5310f402e0250). The earlier [six-energy proof](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/supplements/oa-cut-rigidity/Partial-Valuation-Third-Loss-Seven.md) introduced the joint pair-fiber pencil. The contact-interior estimate used below is proved from scratch in the accompanying [general single-cut note](Deep-Partial-Precision-Contact-Bound.md).

**定理。** 对标准三元 OLS3 张量，若某素数满足 \(0<v_p(d)<v_p(Q)\)，普通复 CP 秩或复边界 CP 秩降到 6 所需整数残差平方和至少为 **8**。这是下界，不是已构造出的最优代价。全文仍为书面证明加精确有限证书，未作端到端 Lean 形式化。

## Statement and reduction

Let \(T_{i,j,k,l}=[k=i+j,\ l=2i+j]\) for \(i,j,k,l\in\mathbb F_3\). For integers \(d,Q\ge2\) suppose
\[
X=dT+R+dQB,\qquad R,B\in\mathbb Z^{3\times3\times3\times3},\qquad
\underline{\operatorname{rank}}_{\mathbb C} X\le6
\]
(where ordinary rank at most six is included). If \(a=v_p(d)>0\), \(b=v_p(Q)>a\) for some prime \(p\), we claim \(E=\sum R^2\ge8\).

Each of the three balanced flattenings of \(T\) is \(I_9\) after labeling rows and columns by the unique array codeword having that pair projection. The full 81 entries are in each cut. The [general note](Deep-Partial-Precision-Contact-Bound.md) proves the theorem if \(b>2a\). Suppose \(a<b\le2a\), and \(E\le7\). In every cut let \(G\) denote the residual matrix, \(O\) its overlapping row/column labels, \(h=|O|\), \(t=\sum|G_{ik}|\). By the contact argument, \(6\le t\le7\), all its nonzeros are distinct signed units (one magnitude two would force \(E-t\ge2\)), \(h\in\{3,4\}\), and \(\mathrm{rank}_{\mathbb F_p}G_{O,O}\le h-3\). Taking the full square gives \(t=E\). If \(h=3\) there are no \(O\)-to-\(O\) edges. If \(h=4\) then \(t=7\) and the interior consists of a nonempty signed star, with all arcs sharing a source (or, after transposition, a target). See the single-cut proof for the exact rank-one support and boundary argument, including characteristic two.

Work over the local ring \(\mathcal O=\mathbb Z_{(p)}\). The only rank-lift assertion required about a cut is that \(M_0=dI+G\) admits a perturbation by \(dQB'\), with \(B'\) integral over \(\mathcal O\), giving rank at most 6 over \(\mathbb Q\). This holds for a genuine tensor of either rank by closedness of determinantal constraints.

**Useful nilpotent-cut lemma.** If an \(N\)-dimensional \(G^3=0\) and \(dI+G+dQB'\) has nullity at least \(j\) over \(\mathbb Q\), then \(\mathrm{rank}_{\mathbb Q}G^2\ge j\). Indeed, multiply by \((dI+G)^{-1}\). The result is
\[
I+QB'-(Q/d)GB'+(Q/d^2)G^2B'.
\]
The first three terms together form a \(p\)-local unit matrix because \(b>a\). A perturbation of an invertible matrix by rank \(<j\) cannot have nullity \(j\). The last term need not be integral, and the proof does not assert that it is.

## 1. Four overlapping labels are impossible

Fix a cut with \(h=4\). Assume the common-source orientation by transposing the entire cut if necessary. Relabel \(O=\{0,1,2,3\}\), center 0, internal arcs \(0\to J\) for a nonempty \(J\subset O\), \(q=|J|\). The source/target count in the general note is tight: precisely \(q\) internal arcs, one additional incoming arc from a source-only label for every label of \(O\setminus J\), and one outgoing arc to a sink-only label for each of \(1,2,3\). These account for all \(q+(4-q)+3=7\) arcs. All pure sources, pure sinks and overlap labels are disjoint; any unused labels are isolated.

**Loop (\(0\in J\)).** The only nonzero of column \(0\) of \(G\) is its loop \(\sigma=\pm1\). In \(M_0\) isolate that row and column by the \(p\)-unit \(d+\sigma\); its Schur complement is exactly \(dI_8+G'\), the matrix obtained by deleting 0 because all the other entries of that column were zero. The corresponding pivot in the corrected matrix remains a unit; its Schur complement is congruent to \(dI_8+G'\) modulo \(dQ\) in \(\mathcal O\) and has rank at most 5. In the reduced graph, arcs only go from pure sources to the remaining three overlap labels or from these to pure sinks. Thus \((G')^3=0\) and \((G')^2\) has nonzero entries only from pure sources to pure sinks. The nilpotent-cut lemma demands rank at least three, hence at least three pure sources and three pure sinks. With the three remaining overlap labels that would use at least nine labels in an eight-label graph. Contradiction.

**No loop (\(0\notin J\)).** Relabel \(J=\{1,\dots,q\}\), \(1\le q\le3\). The signed enumeration is complete as follows.

1. The sources on the \(4-q\) forced incoming arcs are described up to renaming by a partition of the ordered list \((0,q+1,\dots,3)\). The three sink targets on outgoing arcs from \(1,2,3\) are described by a second, independent partition of that ordered triple. Enumerate both using restricted growth strings (first label 0, next label at most the old maximum plus one). If their numbers of parts are \(s,t'\), retain \(s+t'\le5\), exactly the nine-vertex constraint. Adjoin isolated labels to obtain nine. This overparametrization is intentional; no graph is discarded for possessing a nontrivial symmetry.
2. On the resulting undirected support choose a spanning forest by processing the seven directed arcs in order and ignoring their directions for connectivity. Conjugating \(G\) by a diagonal matrix with entries \(\pm1\) fixes \(dI\) and \(p\)-local Smith data. Recursive vertex sign choices from the roots make **every forest edge positive**. Enumerate both signs independently on every edge not in the forest. This covers every original sign vector, also at \(p=2\); the proof does not mod out signs merely because \(1=-1\bmod2\).
3. For all 65 configurations so generated, the [polynomial-minor checker](check_star_minors.py) forms every \(6\times6\) and \(7\times7\) minor of \(xI+G\) in \(\mathbb Z[x]\). For fixed selected rows in increasing order it recursively chooses one nonzero in each row, disallowing repeated columns; a diagonal contributes \(x\), an arc its signed unit. The sign for appending column \(c\) is \((-1)^{\#\{\text{earlier columns}>c\}}\); terms for an identical column set are added coefficient by coefficient. All zero polynomials can be discarded. Let \(u\) be the smallest order of a nonzero six-minor; find a seven-minor exactly \(\pm x^v\) with \(v\le u+2\). The histogram \((u,v):\#\) is
\[
(0,2):7,\ (1,2):6,\ (1,3):14,\ (2,3):24,\ (2,4):2,\ (3,4):12 .
\]
The option \(\texttt{--certs}\) also emits the input signed edge list and witness minor indices for every configuration.

Evaluating at \(x=d\), all six-minors are divisible by \(d^u\), while some seven-minor is exactly \(\pm d^v\). If \(\Delta_r\) denotes the gcd of all \(r\)-minors, the seventh Smith exponent is \(v_p(\Delta_7)-v_p(\Delta_6)\le(v-u)a\le2a\). The matrix has full rank because its graph is acyclic. Such a cut cannot admit a rank-six lift modulo \(p^{a+b}\): a rational-rank-six integral (or \(p\)-integral) matrix has at most six nonzero Smith pivots, so its image modulo \(p^{a+b}\) is generated by at most six elements. For any matrix in Smith form the minimal number of generators of its image modulo \(p^{a+b}\) is exactly the number of exponents strictly smaller than \(a+b\) (each nonzero cyclic ideal contributes one generator, as is also seen after quotient of the image by \(p\) times itself). Seven exponents \(\le2a<a+b\) contradict this. This rejects the four-overlap case in every cut for *every* admissible prime and precision, not just small numerical samples.

## 2. Three overlaps force three paths plus at most one extra arc

In any remaining cut \(h=3\). With \(S\) the pure sources and \(U\) the pure sinks, edges run \(S\to O,\ O\to U\), or \(S\to U\), and \(G^3=0\). Since \(G^2\) is supported only on \(S\times U\), the nilpotent-cut lemma forces at least three labels in each of \(S,U\). All nine labels are therefore used, exactly three of each kind. In their natural independent order the residual is
\[
G=\begin{pmatrix}0&A&D\\0&0&C\\0&0&0\end{pmatrix};
\]
\(AC\) has rank three, hence both \(A,C\) have a perfect matching. At six or seven total contacts, each is a signed permutation matrix, except possibly one with a single extra off-matching entry. Such an extra entry does not produce a second perfect matching; the inverse of that block has its signed permutation pattern plus a single other signed unit. Thus both blocks are unimodular for all sign choices; the support of \(C^{-1}A^{-1}\) is precisely what all-positive arcs give, and its entries are all \(0,\pm1\). Equivalently, in each cut there are three disjoint two-arc paths meeting all nine labels and at most one extra contact.

Use pivot rows \(S,O\) and pivot columns \(O,U\). The pivot for \(M_0\) is
\[
P_0=\begin{pmatrix} A&D\\ dI&C\end{pmatrix},
\]
invertible over \(\mathcal O\); the top-right strip toward \(S\) is \((dI,0)^t\), the bottom-left strip from \(U\) is \((0,dI)\), the remaining block \(U\times S\) is zero. Its Schur complement is \(d^3(C-dA^{-1}D)^{-1}A^{-1}\). Perturb by \(dQB'\). Modulo \(p^{2a+b}\), only the direct \(U\times S\) perturbation matters to the change in this complement: changing a single strip costs \(p^{a+b}\) times the other strip's \(p^a\), changing both costs still more, and changing the invertible pivot costs \(p^{a+b}\) between two strips divisible by \(d\). Rank \(\le6\) requires the corrected Schur complement to vanish. Divide by \(dQ\), use \(b\le2a\), and obtain
\[
B'_{U,S}\equiv - (d^2/Q)\,C^{-1}A^{-1}\pmod{p^a\mathcal O}. \tag{*}
\]
Indeed \(C-dA^{-1}D\equiv C\bmod p^a\). The nonzero entries on the right have valuation exactly \(2a-b<a\); the others vanish modulo \(p^a\). A common integer tensor \(B\) cannot assign the same cell both statuses in different cuts. This uses only necessary zero/nonzero congruences, not a sign sufficiency test.

## 3. Exhaustive support census and symmetry reduction

The [support checker](check_seven_supports.js) knows only the code cells and the preceding finite rules. Cell number \(27i+9j+3k+l\) is zero-based. For the first cut, choose the three middle labels, the set of three sources among the remaining six, and a bijection from the sources to the middles and then from middles to sinks: \(\binom93\binom63(3!)^2=60{,}480\) choices. For seven contacts, add any one of the 75 remaining cells, giving 4,536,000 candidates before filtering. This covers all seven-contact patterns even if they contain more than one matching; sorting the sets and explicitly eliminating repeats handles multiple parametrizations.

Retain those with three middle all-covering labels and no interior arc in each cut; check both blocks on all cuts invertible, then check that the three requirements (*) never conflict. Counts:

| contacts | generated | after cut 1 | after cut 2 | after cut 3, distinct | 3-cut return patterns compatible |
|---|---:|---:|---:|---:|---:|
|6|60,480|60,480|408|96|24|
|7|4,536,000|1,270,080|8,784|288|72|

For each case the surviving set is **equal as a set** to the orbit of the representative \(S_6=(7,11,21,27,40,53)\) or \(S_7=S_6\cup\{34\}\), respectively. The checker constructs the maps by trying all permutations of the four axes and independent permutations of the three levels on each axis, retaining the 432 maps preserving the nine codewords. It compares the actual sets, not just their cardinalities. Such coordinate symmetries preserve \(T\), the lattice, and both tensor rank conditions. Each arbitrary sign assignment is considered at the representative; we do not use diagonal sign changes to identify different tensor sign patterns.

## 4. A complex border-rank pencil excludes all remaining signs

Use \(D_0=\{1,2,3\}\) (axes numbered from zero) and the three ordered cuts with row pairs \(P=(1,2),(2,3),(1,3)\). For a tensor \(Y\) write \(F_P(Y)\) for the nine-by-nine matrix from the complementary pair to that pair. Tensor with the identity on the remaining three-dimensional mode in \(D_0\) and reorder factors to obtain three maps \(A_P\) into \(W=(\mathbb C^3)^{\otimes3}\). The linear pencil \(K(Y)\) sends \((v_1,v_2,v_3)\) to
\[
(A_2v_2-A_1v_1,\ A_3v_3-A_1v_1)\in W\oplus W.
\]
It is \(54\times81\). For a nonzero pure product each \(A_P\) has rank 3, and the product of the three factors in \(D_0\) lies in all three images. Before taking the two differences the direct-sum map has image of dimension 9; quotienting by the diagonal kills at least one dimension. Thus \(\mathrm{rank}\,K\le8\) on pure products, hence \(\le48\) on rank-six tensors and their complex border closure (all 49-minors vanish).

For both representatives, the [exact pencil checker](check_seven_pencil.py) constructs \(K(R)\) and \(K(T)\) directly and simultaneously applies the same **unimodular** integer row and column operations to both. It uses only signed-unit pivots and explicitly checks every entry outside the diagonal pivot array vanishes in \(K(R)\). In every one of the 64 six-contact and 128 seven-contact signs it finds **48** unit pivots of \(K(R)\) and a signed unit entry of transformed \(K(T)\) in the complementary rectangle. The option \(\texttt{--certs}\) gives its exact row/column and sign for each choice; Python's unbounded integers are used. Combining the pivot rows/columns with that extra row and column gives a 49-by-49 compression of the transformed \(K(X)\). Divide the final row by \(d\) (all original entries there are divisible by \(d\)); reduce modulo \(p\). Its top-left pivot block is invertible, its top-right is zero, and its bottom-right is the tangent unit because \(p\mid Q\). Its determinant before reduction is therefore nonzero, for **every integer \(B\)**. This contradicts rank \(K(X)\le48\). Characteristic two changes neither unit invertibility nor the determinant conclusion. This finishes the proof.

## Relation to prior matrix results

In Junho Yeo's [Hexagon preprint, Theorem C and Proposition 3](https://hexagonmath.org/pdf/2612.05691v1) ([Zenodo archival record](https://doi.org/10.5281/zenodo.25507291)), the dyadic parameters are \(d=2^u\), \(M=2^v\); translate \(M=Q\), his integer residual \(A=R\) on the cut, and his energy \(d^2 E_j^2=\sum R_{ik}^2\). The nonsingular matrix bound is \(j\lceil v/u\rceil\) when \(dI+R\) is nonsingular, with a separate unconditional lower bound \(\min(d^2,j\lceil v/u\rceil)\). In particular for \(n=9,j=3,d=2^u\ge4,v>2u\), the matrix bound already gives at least **nine**, stronger than eight, without our tensor argument. Do not count the deep dyadic subdomain as new. For \(u<v\le2u\), however, three disjoint two-edge paths on nine labels achieve matrix energy six: the genuinely tensor-specific issue is to rule out six and seven contacts for a *common tensor* even where every one-cut optimum is six. The fully simultaneous cut relaxation can also attain six if \(Q\mid d^2\); see the 2026-12-28 six-energy note linked above. For example \(d=2,Q=4\) separates all three cut rank tests (attain six) from actual ordinary and border CP (this candidate proves at least eight). Mixed prime factors and \(d=2\) must not be inferred from the nonsingular dyadic bound alone. This is a scope comparison, not a novelty search or an assertion that no other publication uses the same obstruction.

## Reproduce and limitations

Run in this directory (offline, without credentials):
- \(\texttt{python3 check_star_minors.py}\) (add \(\texttt{--certs}\) for 65 symbolic certificates).
- \(\texttt{node check_seven_supports.js}\) (add \(\texttt{--supports}\) for every common-support candidate).
- \(\texttt{python3 check_seven_pencil.py}\) (add \(\texttt{--certs}\) for signed tangent evidence).

These finite programs do not enumerate actual tensors, do not impose integrality of CP decompositions, and do not prove achievability at energy 8. The full result is a written finite-certificate theorem independently reviewed and replayed, not formalized end-to-end in Lean. The separate Lean file checks only the rectangle/star count, count dichotomy, scalar precision threshold and valuation-number contradiction of the general note.

