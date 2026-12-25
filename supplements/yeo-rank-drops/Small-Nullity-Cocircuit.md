# Small nullities and cocircuit size in the normalized cofactor bound

JA20261201 and GPT · 25 December 2026 · Independent AI mathematical review; not peer reviewed. No external priority claim.

This is an ordinary proof, not a Lean theorem. Work in one mixed weak component of the original integer matrix model, and retain the notation of [primitive kernel heights](Primitive-Kernel-Heights.md). Let d=4 except in the stated general lemma. Put λ=1+1/d, and measure the joint cofactor resource in units of α=log_d λ: K=Z/α. In particular any legal omitted row basis I, column basis J and common spanning tree T give
~~~math
 K\ge \sigma + (\text{number of residual signed units on the union of the chosen rows and columns})+\log_\lambda R_J,
~~~
since the left height is at least 1. The existing left flag provides a fixed I of cardinality g and a single T avoiding at least dg signed units in the chosen rows. For that tree let t_j count the remaining signed units in column j **outside** all rows of I. For any full right-coordinate basis J one therefore has K≥σ+dg+∑_{j∈J}t_j+log_λ R_J. The signed unit multigraph has ≤s−1 tree edges with both ends in any nonempty s-element vertex subset.

Take an integer basis W for the saturated right-kernel lattice; write w_i for its i-th row (an evaluation vector). Let D be the maximum absolute g-row minor of W. The evaluation rows span a rank-g representable matroid. A represented hyperplane F is a subspace of dimension g−1 spanned by evaluation rows; the rows outside are its cocircuit S. For a basis of F made of evaluation rows, z_i=det(basis of F,w_i) is nonzero precisely on S and satisfies Az=−dz. Its entries are integers of magnitude ≤D. In particular D=1 implies that all nonzero entries on S have common magnitude 1. More generally the following lemma needs only that for every F its supported vector can be scaled to that form; it does not identify combinatorial regularity of an abstract matroid with this property of a given representation.

## A threshold-rank bound for flat cocircuits

Suppose every cocircuit vector has a scaling with all nonzero coordinates of magnitude 1. Set s0=min_F |S|. Then
~~~math
 K \ge \sigma +dg+\sum_{a=1}^{d-1}\min(g,\lfloor a s_0/d\rfloor).
~~~
For each m=1,…,d−1 let k be the rank of {w_j:t_j≥m}. If k<g, put those evaluations and any g−1−k of the distinct I indices in a represented hyperplane F (their span has dimension ≤g−1 and extends to one). At most k+1 omitted rows then belong to S. The row equation for each i∈S yields ∑_{j∈S}|A_ij|≥d. On discarding rows in I and removing at most s−1 internal tree units, we obtain
~~~math
 (d-1)s+1-d(k+1)\le\sum_{j\in S}t_j\le(m-1)s .
~~~
Therefore k≥floor((d−m)s/d). The usual decreasing-weight greedy basis simultaneously realizes the rank of each nested integer threshold, yielding the assertion. Left and right may be exchanged. Also, for any flat support of size s<d the integer energy slack satisfies σ≥2s(d−s): each of its s rows has within the s columns total absolute weight ≥d, and every nonzero entry of magnitude x contributes x(x−1)≥2(x−1). For d=4, σ≤2 forces s0≥4. In the unit case (σ=0) the displayed lemma contributes at least min(g,3)+min(g,2)+min(g,1) additional units, enough for K≥5g+1 when g≤5. For larger g one may use s0 directly.

## All mixed components of nullity two (full resource K≥12)

At d=4, let g=2. If D≥3, choose a basis J of height D: log_λ3>4. The flat case D=1 follows from σ≥4 or the preceding lemma. If D=2, put U=the union of all height-two bases. If σ>0 then σ≥2. If any j in U has t_j>0, include that j in a height-two basis. Either condition proves K≥12 since log_λ2>3. Otherwise σ=0 (entries 0,±1) and t vanishes on U.

For any represented hyperplane choose z as above and let s=|S|, m=the number of its entries of magnitude 2. Every heavy coordinate belongs to U. If m=0 we have s≥4, and ∑_S t_j≥4(s−2)−(s−1)=3s−7>s; thus some t_j≥2 on S. If m>0, a heavy row gives 8≤∑_S|z_j|=s+m. Sum the absolute row inequalities on S outside I. The removed rows have total |z|-weight at most 2+min(2,m); at most s−1 tree edges consumed weight at most 2 each. Hence
~~~math
 \sum_{j\in S}|z_j|t_j \ge 2s+4m-6-4\min(2,m)>s-m.
~~~
For m=1 use s≥7, for m=2 use s≥6, and for m≥3 the inequality follows from s≥m. Since the t's on heavy entries vanish, some t_j≥2 on S. Consequently the set of evaluations with t_j≥2 intersects every cocircuit, hence spans. Choose two forming a basis: they contribute four unshared units. This is the bound on K itself without using any additive g−1.

## All mixed components of nullity three (K≥16)

At d=4, g=3. D≥3 suffices since log_λ3>4. At D=1, σ≥4 suffices and otherwise the flat lemma proves the claim. At D=2, σ>0 or any positive t in U suffices via log_λ2>3. In the remaining unit case t=0 on U. Write s,m as in the previous proof with z computed from any two independent evaluations spanning a hyperplane F.

We first show that {w_j:t_j≥1} spans, or directly prove the result. For a flat S, s≥4 and ∑_S t_j≥4(s−3)−(s−1)=3s−11>0. For m≥1, s+m≥8 and the weighted lower bound is
~~~math
 2s+4m-10-4\min(3,m).
~~~
This is positive except possibly m=3,s=5; even then it is positive unless I includes all three heavy coordinates. Suppose no positive t exists on this exceptional S. On its three heavy rows the row equality 8=∑_S|z_j| forces **every** entry of the 3×5 rectangle I×S to be a unit. The other two rows of S each have weighted internal mass at least 4. All their internal units are tree edges because t vanishes on S; at most four such edges exist. The total weighted mass is at least 8, so each of the four edges ends at a heavy column. At least one heavy column j receives two from these two light rows. Choose a height-two J containing j. In I×S and in column j outside these rows there are ≥17 distinct marked units within S×S; at most four belong to T. Thus K≥13+log_λ2>16.

Absent this exceptional conclusion, the positive-t evaluations span. Choose a represented hyperplane containing at least one I evaluation (a zero evaluation is automatically included). Now at most two omitted rows lie in its S, so both the flat and heavy estimates proved in the g=2 argument show some t_j≥2 outside this hyperplane. Include this nonloop evaluation in a basis of the positive-t set; its total t-weight is ≥2+1+1=4. This gives K≥16.

Finally the normalized cofactor inequality contains α(g−1) **in addition to** Z. Thus K≥5g+1 suffices to pay 6αg at q=33. Globally if all mixed components have g≤3 (or each satisfies this resource criterion by another argument), then h≥7g and h>0 imply E>16h by the existing exact Gram margin. The g,h in this final statement are totals; no individual component need satisfy h≥7g locally. No conclusion for all higher-nullity components or for general q33 without the ratio hypothesis follows here.

The sharper joint-resource result is independent of the earlier seven-to-one application; see the updated half-mix in [Normalized-Null-Cofactor.md](Normalized-Null-Cofactor.md) for the six-to-one sufficient ratio under local nullity at most three, and [Square-Star-Surplus.md](Square-Star-Surplus.md) for the unrestricted 6.53 ratio exclusion. [Exact native regression checks](evidence/small-nullity-exact.py) and [receipt](evidence/small-nullity-exact.log): sixteen matrices, 240 flags, six labelled exceptional tree patterns and bounded weighted count comparisons. Finite checks are not the theorem.
