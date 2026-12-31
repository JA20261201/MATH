# Energy twelve versus genuine four-slot rank six

**Recovery version, 2026-12-30 (Beijing). Not peer reviewed.** The original version and independent audit existed before the workspace reset; this package reconstructs the proof and finite verifier from the preserved mathematical record. It is not the original byte-identical release. The current scripts must be rerun to establish current verification; see replay logs and manifest. No end-to-end Lean verification is claimed.

Let \(T_{ijk\ell}=[k=i+j,\ \ell=2i+j]\) for ternary indices, and
\[
 X=dT+R+dQB,\quad E=\sum R^2,\qquad d,Q\ge2,\quad R,B\text{ integral}.
\]
No height bound on \(B\), no restriction on the complex rank-one factors. Last-index negation gives the alternative convention \(\ell=i+2j\). Write \(F\) and \(F^{b}\) for the minimum energy with ordinary and complex border CP rank at most six; \(F_{\rm cut}\) for the minimum with all three balanced matrix ranks at most six on **one** tensor.

**Theorem.** If \(d\equiv\pm6\bmod16,\ 8\mid Q\), then
\[
 F(d,Q)\ge F^{b}(d,Q)\ge13,\qquad
 F_{\rm cut}(d,Q)=12\iff Q\mid d+2\sigma,
\]
where \(\sigma=1\) for \(d\equiv6\bmod16\), \(\sigma=-1\) for \(d\equiv-6\bmod16\). In the divisibility phase, the optimal residuals are exactly 24: choose one of four slots, one of three transpositions of its letters, and a sign \(\varepsilon=\pm1\); put \(\sigma\) on the six moved original codewords, \(\varepsilon\) on the six swapped cells, and zero elsewhere. Every such residual admits a common integer lift with all three ranks exactly six. If divisibility fails, every lift of every one of these particular 24 residuals has all three cut ranks nine. Other energy-twelve arrays are ruled out only for simultaneous cut ranks at most six, not necessarily rank nine on every cut. In particular every \(Q=8\) case has a genuine strict gap. At \((d,Q)=(6,8)\) there is a six-product integer lift of energy 51, so \(13\le F^b\le F\le51\); exact attainment at 13 is not claimed.

## 1. Finite support classification at modulo sixteen

Overall negation reduces the negative residue class to \(d\equiv6\). In each cut, label rows and columns by the unique projecting codeword; the target becomes \(I_9\). As \(16\mid dQ\), a rank-six lift requires at most six nonzero Smith entries of \(6I+G\) modulo 16, \(G\) being the residual cut. Conversely, for one matrix modulo 16, the number of nonzero entries in its integral Smith diagonal modulo 16 is the minimum rational rank of an integral lift: replace the diagonal entries divisible by 16 by zero and undo the unimodular transformations. Thus component-local loss is additive on disjoint connected support blocks, even if the unknown actual lift is not block diagonal. This is only a single-matrix statement.

**Contact bounds.** Work over \(\mathcal O=\mathbb Z_{(2)}\). A rank-\((n-k)\) lift of a residual block is \(6N+G\), with \(N=I+(16/6)Z\) locally invertible. Split \(G=USV^t\) into \(t=\sum|G_{ij}|\) signed unit contacts: \(U,V\) have standard basis columns and \(S\) is diagonal with signs. Put
\[
 K=6I+V^tN^{-1}US,\quad C=V^tUS,\quad H=K-C.
\]
The maps \(x\mapsto V^tx\) and \(y\mapsto-N^{-1}USy/6\) are inverse kernel isomorphisms, so \(\operatorname{rank}K=t-k\). Let \(O\) be the labels that occur both as contact sources and targets, and \(h=|O|\). After independent row/column permutations \(C\) has \(h\) disjoint rank-one unit blocks, so its rational and binary ranks both equal \(h\). Reduction of \(K\) gives \(h\le t-k\). Since \(H/6\equiv I\bmod2\), the rank inequality for \(H=K-C\) gives \(h\ge k\). Furthermore \(L=-H^{-1}C\) has a \(k\)-dimensional fixed subspace in its \(h\)-dimensional image, so \(\operatorname{rank}(L^2-L)\le h-k\). Multiplying by \(6H\) gives the integral matrix \(C(6H^{-1})C+6C\), congruent to \(C^2\bmod2\). Since \((C^2)_{uv}=G_{k_u,i_v}\sigma_v\), choosing one contact for each overlapping source and target exhibits \(G_{O,O}\) up to column signs as a submatrix. Hence
\[
 E\ge t\ge2k,\quad k\le h\le t-k,\quad
 \operatorname{rank}_2G_{O,O}\le h-k,\quad
 \operatorname{rank}_2G\le n-k.
\]
These apply to every component using the rank-lift equivalence above.

In an entire cut of loss at least three, any coefficient of magnitude at least four costs too much at energy <=12. A magnitude three leaves \(t\le6\), with equality only for one magnitude-three cell plus three distinct unit cells. Then \(t=6,k=h=3\), and the inner matrix has binary rank zero. All four occupied cells are odd, so none connects two labels of \(O\). But three overlapping labels need six separate incoming and outgoing incidences, impossible with only four occupied cells each providing at most one such incidence. Thus only magnitudes one and two enter the enumeration, including the possibility of three doubles.

**Complete finite generation.** The standalone reconstructed source is in exhaust.cpp. Enumerate all trees by adding a leaf in every position and canonicalizing under simultaneous label permutations; every tree has a leaf. Repeatedly insert all missing unordered edges through 12 edges, thereby generating all connected simple graphs on each \(n\le9\) because every connected graph contains a spanning tree. Canonicalization sorts exact invariant incidence histograms and exhausts every permutation within tied classes; the minimized key records every edge, so no nonisomorphic graph collapses to another. For each underlying graph try both single directions or both directions on every edge, all loop subsets, and every choice of up to three magnitude-two entries consistent with energy <=12. A signed spanning forest can be made positive by diagonal sign conjugation, preserving \(6I\) and Smith data. Try every independent sign for the remaining arcs. This gauge is used only in a single cut; whole unsigned types are retained if some signing passes.

The contact filter is the displayed necessary condition. Each component of energy \(e\) must supply at least \(\max(0,3-\lfloor(12-e)/2\rfloor)\) local loss, since all other components have at most \(12-e\) energy and every loss costs at least two. Count nonzero Smith entries modulo16 by unit-pivot elimination; when the active block is all even, divide that block by two and halve the modulus. Record the maximal loss, capped at three, whenever it meets the component threshold.

The second program all.cpp assembles all multisets of these components using at most nine vertices and energy twelve, total loss at least three. It canonicalizes the full support (isolated unused labels are irrelevant). It then restores **all \(9!\) simultaneous label assignments**, with no assumption about the completeness of an affine label reduction. Rebuild the three projection maps independently from the actual codewords. Each labeled first-cut support must belong to the first-cut list under both other cut maps. Finally restore all signs and check the three Smith counts by a different algorithm, which chooses a least-valuation pivot in the active block and clears its column modulo16.

The previously verified exact outputs, also asserted by the reconstructed final code, are:

| Energy | first-cut forms | distinct labeled supports | pass cut2 | pass cut3 | pass both | signs tested | signed survivors |
|---:|---:|---:|---:|---:|---:|---:|---:|
|11|1|45,360|0|0|0|0|0|
|12|18|1,452,780|12|12|12|49,152|24|

There are no forms at smaller energies. The checker compares the signed survivor set literally with the 24 transposition arrays described in the theorem for \(\sigma=1\). This exhausts all necessary Smith conditions up to energy12, without assuming the lifts or signs are integral factors of a CP decomposition. The proof of existence for common cuts is separate below.

## 2. Genuine border rank excludes both surviving signs

The four projective linear forms of the code exhaust the dual projective line of \(\mathbb F_3^2\). GL2 and input translations act by slot permutations and independent level relabeling; they carry any distinguished slot to the fourth, its fixed letter to zero, and hence the transposition to reflection. Independent sign relabeling of the last two slots gives the equivalent words \((x,y,-x-y,x-y)\). All these operations preserve the model, energy and both ranks.

Call the ordinary slots \(A,B,C\). Reflection in the fourth slot while holding any ordinary letter fixed interchanges the other two ordinary letters. Each ordinary pair image has three singleton pivots (diagonal, fixed coefficient \(d\equiv6\)) and three two-word blocks
\[
 \begin{pmatrix}7&\varepsilon\\\varepsilon&7\end{pmatrix}\pmod {16}.
\]
Suppose complex border rank is at most six. Select one column per block; divide singleton columns by \(d\), moved columns by their odd pivot coefficient. In the local ring \(\mathbb Z_{(2)}\) the pivot matrix \(H\) is \(I\bmod8\), with non-singleton columns congruent to identity modulo16. It is invertible, so all three pair ranks equal six and the selected columns span their exact rational images.

In each off-diagonal ordinary pair, choose a pivot orientation. Subtract \(7\varepsilon\) times its pivot row from its nonpivot row, and multiply the resulting row by \(H^{-1}\) to express the chart. The row difference is zero modulo16 on non-singleton columns and modulo8 on singleton columns. These columnwise divisibilities remain true under \(H^{-1}\) since \(H^{-1}-I=H^{-1}(I-H)\). The pair annihilator on \(AB\) thus consists of equations with the following forms, and likewise for \(AC,BC\):
* \(\varepsilon=+1\): \(R^{AB}_{ij}=a_i b_j+a_j b_i+8h^{AB}_{ij}\).
* \(\varepsilon=-1\): \(R^{AB}_{ij}=a_i b_j-a_j b_i+8h^{AB}_{ij}\); the reduction of \(h^{AB}_{ij}\) modulo 2 has one off-diagonal monomial (because \(-7=9=1+8\bmod16\)) and a sum of diagonal monomials. Upon identification of all lists with \(X\) it is \(X_iX_j\) plus a sum of squares. Orient consistently, taking \(R_{ji}=-R_{ij}\) for the negative sign. Its reduced corrections are orientation-independent.

**Border-rank incidence.** Approximate the complex border-six tensor by generic six-product sums. Independence of the six projections on each ordinary pair is a nonempty open condition; the three conditions hold simultaneously on the irreducible product parameter space. On those sums, evaluation at the six triples annihilates the ideal generated by the three pair-annihilator spaces and has rank six in multidegree \((6,1,1)\): interpolate on the independent \(AB\) products, then multiply by suitable powers of forms nonvanishing on the finite factors in \(A\) and \(C\). Take one simultaneous Grassmannian limit of all pair spans. Containment of the actual pair images and the quotient-dimension lower bound are closed (multiplication-matrix minors). As actual dimensions are six, the planes equal the actual images. Thus the degree-\((6,1,1)\) quotient has dimension at least six over \(\mathbb C\), hence over \(\mathbb Q\).

Now saturate the rational span of those pair-ideal multiples in the ambient free local module of this fixed degree. Its quotient is free over the local PID, so reduction modulo two preserves dimension. The primary swaps identify monomials with the same multiset of eight labels, since the six \(A\)-positions commute and pair relations allow swaps between lists. This yields the degree-eight piece of the ordinary polynomial ring on \(X_0,X_1,X_2\), prior to any extra relations from saturation. All divisions below take place **after multiplying by an arbitrary degree-five word in the A variables**. Their numerators therefore belong to the chosen span; a coefficientwise divisible numerator may be divided in its saturation.

**Positive swap.** For \(k=i\) or \(j\), the primary part of \(R^{AB}_{ij}c_k+R^{AC}_{ij}b_k+R^{BC}_{ij}a_k\) is twice the three placements of the repeated multiset. Divide by 2; after reduction the corrections vanish (multiples of 8), giving \(X_kX_iX_j=0\) with all degree-five multipliers. Every mixed degree-eight monomial contains a repeated and a distinct label, so is killed. The quotient dimension is at most three, contradiction.

**Negative swap.** Set
\[
 S_{ij,k}=R^{AB}_{ij}c_k-R^{AC}_{ij}b_k+R^{BC}_{ij}a_k.
\]
For \(k=i\) or \(j\), its primary differences telescope exactly to zero. For distinct \(i,j,k\), its primary part is the alternating six-term sum, and that of \(S_{ik,j}\) is its negative. Divide the repeated sum by 8 and the distinct sum \(S_{ij,k}+S_{ik,j}\) by 8. Reduce and identify lists as above. Put \(H_{ij}=X_iX_j+G_{ij}\), where \(G_{ij}\) is the sum of the three diagonal corrections (a sum of squares). Three off-diagonal contributions reduce to one. The cubics are
\[
 X_iH_{ij}=X_jH_{ij}=0,\qquad X_kH_{ij}=X_jH_{ik}\quad(i,j,k\text{ distinct}),
\]
with every degree-five multiplier. In the ring modulo these cubics \(X_t^2H_{ij}=0\) for every \(t\): for distinct \(t\), multiply \(X_tH_{ij}=X_jH_{it}\) by \(X_t\), using \(X_tH_{it}=0\). Every degree-six word on three letters contains a square. Thus every degree-eight multiple of each \(H_{ij}\) lies in the cubic ideal. Computing degree eight modulo those quadrics introduces no extra relation in that degree beyond those already available. Every product of two variables is a sum of squares in this quadratic quotient; grouping in pairs and iterating Frobenius spans degree eight by the three pure eighth powers. The reduced saturated quotient has dimension at most three, again contradiction.

This proves the energy bound 13, with arbitrary-height integral corrections, on the complex secant closure itself. No reduction of an unknown CP decomposition modulo a prime was assumed.

## 3. Exact arithmetic phase for the common three-cut problem

Return to actual positive \(d\equiv\pm6\bmod16\). Put \(w=d+\sigma\), \(D=w^2-1=d(d+2\sigma)\). In any balanced cut, label by codewords. The unlifted residual-plus-target matrix for any classified signed pattern has three singleton blocks \([d]\) and three moved blocks
\[
 \begin{pmatrix}w&\varepsilon\\\varepsilon&w\end{pmatrix}.
\]
Each moved block has a unit entry and determinant \(D\); integer unimodular elimination gives Smith entries \(1,D\) up to signs. The whole cut has one Smith divisibility chain \(1,1,1,d,d,d,D,D,D\). If \(Q\nmid d+2\sigma\), choose a prime \(p\) with \(v_p(D)<v_p(dQ)\). All nine entries survive in the same prime-primary modulus \(p^{v_p(dQ)}\), since \(d\mid D\). Hence every integral lift of every classified residual has rank nine in every cut. Other residuals of energy twelve already fail simultaneous cut feasibility modulo16, by Section 1.

If \(Q\mid d+2\sigma\), keep coefficient \(d\) on fixed words and \(w\) on moved original codewords. Choose the swapped coefficients \(\varepsilon\) for the three source words of one moved letter, and \(\varepsilon w^2\) for the three of the other. Since \(w^2\equiv1\bmod dQ\), this is one integral lift of the classified residual. Every cut has three singleton blocks and three rank-one blocks
\[
 \begin{pmatrix}w&\varepsilon w^2\\\varepsilon&w\end{pmatrix}
\]
(up to permutation or transpose); the determinant is \(w^2(1-\varepsilon^2)=0\). Therefore all three ranks are exactly six on the same tensor. All 24 signed arrays attain energy twelve, and no smaller energy is feasible by Section 1. This proves the iff assertion. Divisibility always holds at Q=8 for these d classes.

## 4. Actual six-product upper at d=6,Q=8

For each fixed first index, relabel the remaining three slots by the local codeword parameter \(j\), giving a three-way diagonal target of weight six. In each local block take the following two products modulo16:
\[
 6e_0\otimes e_0\otimes e_0+
 (0,1,-2)\otimes(0,8,1)\otimes(0,1,-2).
\]
The residual is \(R_{111}=2,R_{121}=1,R_{122}=R_{221}=R_{222}=-2\), all other cells zero, cost17. Modulo3 the target vanishes and that residual equals
\[
 2e_1\otimes e_1\otimes e_1
 +(e_1+e_2)\otimes e_2\otimes(e_1+e_2).
\]
Combine the two lists of factor coordinates by the Chinese remainder theorem modulo 16 and 3, giving two integer products with the stated congruence modulo48. Across all three fixed-first-index blocks this gives six fourfold products of residual cost 51. The reconstructed witness.py checks all 81 congruences exactly and all three rational cut ranks six. It also checks both arithmetic phases for many signed residuals, using independent elimination at each prime power; the uniform proof is the Smith calculation above, not the finite samples.

## 5. Recovery and evidence history

Before the workspace reset, the source release was called publish-v3, with SHA256 of its file manifest c474756103521361bc7d7332d95c0b8befac42f87be7910c28df93d468135c3c. It had a clean source replay for the same support census (programs exhaust.cpp, assemble.cpp and all_signs.cpp), with exact counts above and a separate independent audit. The independent audit regenerated all 19 unsigned first-cut forms and the 24 signed survivors with different component enumeration/sign elimination and final all-label restoration; these historical independent files did not survive in the present workspace. The reconstructed source uses the same mathematical coverage but reorganizes the assembly and final all-label verification into all.cpp; it does not claim to be the original source or an independently regenerated second full component traversal. Its newly produced logs have the exact scope stated in the manifest. No Lean module was claimed for this full theorem in the original release; do not infer end-to-end formalization from earlier OARepeatedSlot or DeepPartialContact finite checks.

Public antecedent: Cycle22, immutable commit a7af390d1e420843e42cc22ed1b8507eaf2cc010, https://github.com/JA20261201/MATH/blob/a7af390d1e420843e42cc22ed1b8507eaf2cc010/Cycle22-Results.md . The preceding four-bit analysis and contact proof are public at that commit, and the ordinary repeated-slot incidence method is explained in its supplements/full-oa/oa/FullOA.md. This recovered energy-twelve classification, divided-by-eight variant and higher-Q phase are distinct new refinements. No submission, legal-authorship statement or exhaustive literature priority assertion.

Reproduce all newly reconstructed computation from source with bash replay.sh (C++17 128-bit integer support and Python3). The package contains small source/text files, not huge generated support lists.
