# Weighted subtypes excluded for OLS3 at d=2, 4|Q

For \(T_{ij k l}=[k=i+j,\ l=2i+j]\) on \(\mathbb F_3^4\), let \(X=2T+R+2QB\), \(R,B\) integral, \(4\mid Q\), and suppose ordinary complex or complex border rank of \(X\) is at most six. The following are impossible:

* exactly one residual of magnitude two and at most four of magnitude one, all others zero;
* exactly two residuals of magnitude two and at most two of magnitude one, all others zero.

These are the one-double energy-eight and two-double energy-ten subtypes, **not exclusions of all residuals at those energies**. In the two-double, three-unit (energy-eleven) subtype, both doubles are forced to lie on target codewords; that subtype remains unresolved.

## 1. Complete one-cut classification

All balanced cuts are ordered as \(I_9\) by the array codewords. Write \(G\) for the corrected ordering of the residual, \(O\) for the distinct labels occurring in both row and column positions of nonzero cells. Put \(\ell=\sum|G_{ij}|\) and \(h=|O|\).

The [contact lemma](Deep-Partial-Precision-Contact-Bound.md), valid with repeated unit contacts, implies \(\ell\ge6,\ 3\le h\le \ell-3,\ \operatorname{rank}_{\mathbb F_2}G_{O,O}\le h-3\). Thus fewer units than the stated maxima in either subtype are impossible immediately. It remains to classify four and two units, respectively. To compare the adjacent energy-eleven subtype, also classify three units and two doubles.

Construct every ordered list of \(\ell'\) distinct directed cells with prescribed unsigned magnitudes (here \(\ell'=4\) or 5). Each possible equality pattern on the \(2\ell'\) endpoint slots is a set partition; label the first equivalence class by 0 and each new class by the next unused integer. The resulting restricted growth strings enumerate every partition using at most nine labels once. Distinctness of directed positions avoids counting two different nonzero entries in the same cell. There is no assumption of an injective projection or sign symmetry. Add isolated labels to fill the nine-by-nine cut.

For each graph, retain the contact count and modulo-two rank constraints. Normalize forest-edge signs by conjugating by a diagonal matrix with entries \(\pm1\); the forest is built by ignoring directions and processing arcs in order. This works for both unsigned magnitudes one and two. Enumerate both signs on every nonforest edge (including loops). It covers all original signs and preserves the rank-lift problem, not merely its reduction modulo two.

Since \(2Q\) is divisible by eight, a necessary condition for rank at most six is that \(2I+G\) modulo eight have at most six nonzero Smith factors. This is exact over \(\mathbb Z/8\mathbb Z\): each nonzero Smith factor's image is a nonzero cyclic ideal, whose quotient by twice that image has dimension one over \(\mathbb F_2\). An image of a rank-six integral lift has a generating set of at most six. The [checker](check_weighted_low_support.py) calculates the count by pivoting at odd entries, eliminating a row and column, then dividing the unpivoted trailing matrix by two when all its entries are even. For odd pivots, \(u^2=1\bmod 8\) supplies the exact local inverse, including after division. All entries remain exact residues. The counts are

| #unit cells | #double cells | graph equality patterns | pass contact constraints | at least one signed Smith-compatible pattern |
|---:|---:|---:|---:|---:|
|2|2|3,075|12|2|
|4|1|80,977|144|12|
|3|2|80,977|1,116|66|

In every survivor for the first and second rows, normalized double entries are loops of value −2, untouched by the unit arcs, and the units form disjoint directed two-edge paths (one and two paths, respectively). The code explicitly asserts these properties rather than recognizing just their cardinalities. Loop signs are not changed by diagonal conjugation. In the third row only the assertion that both doubles are loops is used.

## 2. Simultaneous cut exclusion in the equality subtypes

Each cut uses the same residual tensor. A cell giving a diagonal loop in a balanced cut is a target codeword (both projections belong to the same uniquely determined codeword). For the first two subtypes, a double is therefore a fixed deleted codeword, and every unit path avoids its label in every cut.

It suffices to fix one deleted codeword at \((0,0,0,0)\), or two at codewords with input labels \((0,0)\) and \((0,1)\). To see this, the four coordinate linear forms \(i,j,i+j,2i+j\) represent all four distinct one-dimensional dual directions of \(\mathbb F_3^2\). Any invertible affine map on the \((i,j)\) plane permutes these four directions up to nonzero scalar and translation. It therefore induces a permutation of the four axes and independent permutations of the three symbols, preserving \(T\), CP rank, the integral lattice, and energy. Such affine maps are transitive on ordered distinct codeword pairs, as well as on individual codewords.

With \(k\) disjoint length-two paths, the first-cut assignments are obtained by choosing a set of \(k\) middle labels among \(9-\#\text{deleted}\), then an ordered list of \(k\) source labels and an ordered list of \(k\) sink labels from the unused labels (no repetition or collision). Since the middle labels are sorted, the two lists determine the paths uniquely. These assignments exhaust the necessary one-cut shape. The second and third cuts are actual pair projections of the same cells, recomputed from the codewords. They must each have \(2k\) distinct rows, \(2k\) distinct columns, intersection of size \(k\), every edge meeting exactly one overlapping label, and avoid the deleted labels. The first-cut count is 210 for one path with two deletions, and 10,080 for two paths with one deletion. **No pattern in either family passes all three cuts.** The signs play no further role. This proves the two nonexistence statements.

This is an exact finite-certificate written proof, not an end-to-end Lean result or a proof of the full energy minimum. The pure-unit energy-eight case is handled in [the companion proof](Eight-Contacts-At-Two.md); the weighted argument here alone is insufficient.

