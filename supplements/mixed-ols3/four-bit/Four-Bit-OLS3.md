# Why the third balanced cut costs two grid units in ternary OLS3

**Status.** Written theorem with an exhaustive finite certificate and exact integer witnesses. The full result is not in Lean and has not been peer reviewed. No global priority claim.

## Result

Let $T_{ijk\ell}=[k=i+j,\ \ell=2i+j]$ over $\mathbb F_3$; write $X=dT+R+dQB$, with $d,Q\ge2$ integers and $R,B$ integral four-way tensors of side three. The cost is $E=\sum R^2$. The convention $\ell=i+2j$ is equivalent by negating the last coordinate in $\mathbb F_3$.

1. Suppose $v_2(d)=1$ and $8\mid Q$. If all three balanced matrix flattenings of $X$ have rank at most six, then **$E\ge12$**. In fact it is impossible at cost at most eleven even if each cut can choose its own signs on the same absolute residual cells and its own integer lift. Ordinary and complex border CP rank at most six imply all three cut ranks are at most six, without an integrality assumption on the rank-one factors.
2. For $d=2$ and $8\mid Q$, the minima for three simultaneous cuts, ordinary complex CP rank at most six, and complex border CP rank at most six are **all exactly 12**. Delete three of the nine target codewords. The remaining six pure coordinate terms give the upper bound for every $Q$, and all three flattenings have rank six.
3. At the first such precision, $d=2,Q=8$, the minimum for any one cut or any specified *two* balanced cuts of a **single tensor with a common correction** is **exactly 10**. Thus 10 vs. 12 is an actual separation, not simultaneous necessary conditions on three different possible tensors. The single-cut cost lower bound is part of the census below. The pair upper bound is elementary: index cells from zero by $27i+9j+3k+\ell$ and set
   $$
   R=+1\text{ on }\{4,15,20,41,52,64\},\quad R_{75}=-2,\qquad
   B=+1\text{ on }\{27,62\};
   $$
   set other entries to zero. The three exact rational ranks of $2T+R+16B$, in cuts $01|23,02|13,03|12$, are $(6,6,8)$, checked directly by [witness.py](witness.py). In each of the first two cuts there are two disjoint length-three unit paths, a deletion, and the *same* two physical cells close both paths with coefficient 16. Each closed block has rank three. The code automorphisms induced by $\operatorname{GL}_2(\mathbb F_3)$ permute the four coordinate lines by the full $S_4$ (kernel the two nonzero scalars, image of order 24). Indeed the four coordinate forms exhaust the four projective lines in the dual input plane; each change of basis permutes them up to nonzero scalars, which relabel the levels of each mode. The induced action on the three partitions into two pairs is all of $S_3$, hence this example transfers to *any pair of cuts*. The witness checker verifies this action directly.

At $d=2,Q=4$ a different six-product certificate instead gives the exact value 9; this four-bit proof concerns $8\mid Q$ and does not use that smaller-precision certificate.

**中文概要。** 当 $v_2(d)=1$ 且 $8\mid Q$ 时，三种平衡切法都要降到秩六，残差平方和至少为 12；在 $d=2$ 时删去三个码字就能实现，因此普通复秩与复边界秩的最小代价都恰为 12。在 $d=2,Q=8$ 下，只看任意两个切口只需 10，且有同一个张量使两切同时达到。不能把 $Q=8$ 的精确值推到 $Q=4$：后者另有六项显式构造，普通秩和复边界秩的最低代价都恰为 9。

## From low rank to a finite signed support problem

Label both sides of each flattening by its unique projecting codeword, so $T$ is $I_9$ in all cuts. Since $16\mid dQ$, an integer rank-six lift requires the image of $dI_9+G$ modulo 16 to have at most six generators; $G$ is the cut residual. In Smith form a diagonal entry contributes one generator if and only if it is not zero modulo 16. Equivalently this count is the minimum rational rank among *integral* matrices in that residue class: keep the Smith transformations and replace all entries divisible by 16 by zero. This last observation justifies use of rank-lift inequalities on individual connected blocks, without assuming the original correction preserves those blocks.

We may use $d_0=2$ or $6$, since the four possible residues of $d\bmod16$ are $\pm2,\pm6$; overall negation of the tensor simply reverses all residual signs. Write $g$ for the generator count of an $n$-vertex connected block and $k=n-g$ for its local loss. Loss adds over disjoint diagonal blocks.

**Contact screen (included for reproducibility).** Work over $\mathbb Z_{(2)}$. Choose a rational-rank-$n-k$ lift $d_0 I+G+16Z=d_0N+G$ of that block, where $N=I+(16/d_0)Z$ is a local unit. Split all signed entries of $G$ into $t=\sum |G_{ij}|$ signed unit contacts: $G=USV^t$, with standard basis columns of $U,V$ and a diagonal sign matrix $S$. Define
$$
 C=V^tUS,\quad K=d_0I+V^tN^{-1}US,\quad H=K-C .
$$
The two kernel maps $x\mapsto V^tx$ and $y\mapsto -N^{-1}USy/d_0$ are inverses; so $\operatorname{rank}K=t-k$. Let $O$ be the intersection of source and target labels, $h=|O|$. Reordering rows and columns of $C$ gives $h$ disjoint rank-one blocks with unit entries. Thus $\mathrm{rank}(C)=\mathrm{rank}_{2}(C)=h$, and $K\equiv C\bmod2$ yields $h\le t-k$. Since $H/d_0=I+O(2)$, it is invertible and $h\ge\mathrm{rank}(H)-\mathrm{rank}(K)=k$. In particular $E\ge t\ge2k$.

For the inner-block filter put $L=-H^{-1}C$. Its $k$-dimensional fixed space lies in its $h$-dimensional image, so $\mathrm{rank}(L^2-L)\le h-k$. Multiplying by $d_0 H$ gives the integral matrix $C(d_0H^{-1})C+d_0 C$, congruent to $C^2\bmod2$. Since $(C^2)_{uv}=G_{k_u,i_v}\sigma_v$ for target/source labels $k_u,i_v$ and contact signs $\sigma_v$, a submatrix of this matrix, up to column signs, reproduces the inner block $G_{O,O}$. We have the necessary conditions:
$$
 h\ge k,\qquad \operatorname{rank}_2 G_{O,O}\le h-k,
 \qquad \operatorname{rank}_2 G\le n-k.
$$
Every $k\ge3$ global solution of energy at most eleven thus has only magnitudes 1 and 2: a magnitude 3 already costs 9, leaving at most two more unit contacts, hence $t\le5$. A magnitude 4 or greater alone exceeds the budget. Two doubles are permitted.

## Complete enumeration, without an external database

[exhaust.cpp](exhaust.cpp) generates all possible connected blocks. The construction starts from connected simple **undirected** graphs. Enumerate all trees on at most nine vertices recursively by adding a new leaf in every position. Each tree on two or more vertices has a leaf, proving coverage. Grow each size by inserting any missing unordered edge up to 11 edges, deduplicating under simultaneous vertex permutations. Every finite connected simple graph has a spanning tree, so this covers every candidate underlying graph. The canonizer sorts vertices by their incidence counts and exhausts every permutation within each tie class. These counts are isomorphism invariants, and the minimized exact key encodes every incident edge; two inequivalent graphs cannot collapse to one key.

For each undirected graph, put either direction or both on each edge, select a subset of loops, then assign magnitude two to any subset with the allowed total energy (at most two doubles), keeping the remainder unit. This enumerates all integer supports of interest. To optimize the signs on a single cut, fix an arbitrary spanning tree of the actual directed support, ignoring the arrow directions for this purpose. Conjugation by a diagonal sign matrix preserves $d_0 I$ and the Smith condition, and can make the sign on every tree edge positive. Exhaust both signs on each chord, all loops and any antiparallel arrows not in this tree. This sign reduction is **only** used on a single cut. Returning a whole unsigned graph as soon as any signing is feasible weakens, not strengthens, the later exclusion.

Compute the Smith-generator count over $\mathbb Z/16\mathbb Z$ by pivoting on any odd (unit) entry, clearing its row and column, and repeating. If the active block is all even, divide it by two and halve the modulus. The accumulated number of unit pivots before modulus one counts exactly the invariant factors not divisible by 16. An early exit is used only once a candidate cannot improve the best loss so far. A component of budget $e$ need only be retained if a signing gives $k\ge3-\lfloor(11-e)/2\rfloor$, since the other components together have remaining budget at most $11-e$, and their losses together cost at least twice their total number. Loss above three need not be distinguished from three. No connected component containing residual entries is omitted; unused labels are harmless isolated diagonal entries.

[assemble.cpp](assemble.cpp) forms all multisets of these connected blocks with at most nine vertices and cost at most eleven. Signs can be chosen independently between disjoint blocks. First-cut graphs whose attainable total loss is at least three are listed explicitly in [forms.txt](forms.txt). For each graph the program restores all labelings up to 72 directly verified relabelings preserving the three cut arrays (including allowable cut exchanges/transpositions). The cut map is generated by splicing pairs of actual target codewords.

The last step has a second independent check: [all_labels.cpp](all_labels.cpp) ignores this group, the source's incidence formulas, Smith arithmetic and the contact filters. It expands every form under **each of the $9!$ label permutations**. It builds the three cut maps anew by unique matching of the two coordinate projections against the nine actual codewords. For each first-cut support it asks whether the second and third cuts also belong to the expanded first-cut list. The full-label output is:

|$d_0$|Energy|Unsigned first-cut forms|Distinct labeled supports|Also pass cut 2|Also pass cut 3|Pass both|
|---:|---:|---:|---:|---:|---:|---:|
|2|10|1|181,440|828|828|0|
|2|11|12|3,432,240|8,784|8,784|0|
|6|11|1|45,360|0|0|0|

There are no other first-cut forms at energies 0–11. A form means a supplied representative up to simultaneous vertex relabeling. The 13 and 1 counts can also be seen by expanding each representative, deduplicating, and verifying orbit disjointness. Nothing qualifies in all three cuts even allowing unrelated signs and unrelated lifts. This proves the claimed lower bounds. The energy-10 common witness above and energy-12 deletion prove attainment as stated. Do not infer the existence of a rank-six tensor from two cuts (the witness has a cut of rank eight).

## Prior-work boundary and reproducibility

Yeo's [Theorem C](https://hexagonmath.org/2612.05691v1) ([archive](https://doi.org/10.5281/zenodo.25507291)) considers a single matrix and proves a nonsingular lower bound $j\lceil v/u\rceil$ when $d=2^u,Q=2^v$, together with a conditional classification and an unconditional truncated bound. Its matrix-only scope is important here: a *common* energy-ten tensor satisfies two cuts; a single-cut inequality therefore cannot certify the value twelve at $d=2,Q=8$. Compare also [Pullagurla's path construction](https://doi.org/10.5281/zenodo.25181257); we do not claim to invent the path or Smith tools. The compression to these specific 14 first-cut forms, the incompatible OLS3 three-cut condition, and the same-correction two-cut witness are the deliverables. This is not an exhaustive priority inquiry.

Run [replay.sh](replay.sh) with C++17 and Python 3. It regenerates the full connected lists from scratch, checks the expected first-cut forms and exact final all-label counts, and replays the rational witness. No external libraries, external datasets, network, credentials, floats, random seeds, or GPUs are required.
