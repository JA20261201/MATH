# q34 saturation for effective Gram deficit at most two, all dimensions

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

This extends the already published [m≤1 theorem](Q34-Effective-Gram-One-Saturation.md) and the independently audited [m≤2,D=1 theorem](Q34-Effective-Gram-Two-Unit-Excess.md). It uses exact computer-assisted normalized finite forests (not Lean). Source, [exact forest](evidence/q34-m2-D23-reverse-forest.js), [hosted receipt](evidence/q34-m2-D23-reverse-receipt.json), and [native replay](evidence/q34-m2-D23-reverse-forest.log). Independent structural and source audits, plus native replay identical in all 107 case outputs. No unrestricted q34 claim.

## 1. Structural reduction

d=4, let s=dim ker C, a algebraic multiplicity of −4 in A, u exact multiplicity of Gram eigenvalue 16, m=max(0,s−u), R=||A||²−16s, r1=rank X, D=r1−R. In a potential q34 counterexample with R>0, prior rank-bounded saturation covers D≤0, and the stripped Gram three-log theorem gives D≤c_d m<1.814m for m>0. If m≤2 then D∈{1,2,3}. D=1 is covered by the previous m≤2,D=1 theorem (a=s and etaR<60/19, the two H6 residual forests independently replayed). For D=2 or 3, necessarily m=2. Strip s−2 exact Gram16 roots and all zero eigenvalues. The residual positive monic integral Gram polynomial has trace minus degree W'=30−D∈{28,27}. As in the m1 proof, its first a' = a−s+2 roots have product≥16^{a'} (exterior-power eigenvalue bound; strip s−2 roots of exact value16). The audited two-log tangent yields W'>13 a', so a'≤2 and a=s. At least two remaining roots are ≥16 by Gram minmax on K; there cannot be a third because each ≥16 contributes >13 to the nonnegative auxiliary g. Thus there are exactly two such roots.

Use previously audited three-log g(x)=x−1−.512 ln x−.036 ln|x−1|−.085 ln|2x−1|. g(16)≥15−2.617ln2>13.186. For x≥16, g'(x)≥1−.512/16−.036/15−.17/31>.96 (exact rational comparison). Sum g over roots is ≤W' by integer resultants, and each g≥0. Therefore combined excess e of the two high roots above16 satisfies .96e < W'−2·13.186. Ky Fan on K compression of AAᵀ gives 16s+||U||² ≤ top-s Gram sum =16s+e. Consequently

D=2: ||U||²<1.696, since (28−26.372)/.96 = 1.695833…;
D=3: ||U||²<.655, since (27−26.372)/.96 = .654166….

Both rational cap comparisons strict and exact (1696·96>1628·100; 655·96>628·100). The derivative bound is .032+.0024+.17/31<.04. This reduction works for arbitrary rank U and all s.

## 2. Complete residual integer domains

If R≥100D then b1=1+D/R≤1.01, prior published rank-fringe theorem covers. Otherwise R is positive integer <100D, and the same established q35 simulation and E<16h argument as the m1 theorem give 33R>512H and R≤16H−1 for H=h−s>0. Since R<300, H≤19 (the enumerator safely includes H≤20); H=1,2 have no feasible R. The source enumerates exactly all 107 triples (R,H,D): D2 30, D3 77. No dependence on s or absolute k. The predicates require a=s (g=0), satisfied above.

Each tuple has exact integer r1=R+D and r2>R/2, r2≤r1, by the same j2 coarse rank-domain proof/precheck as prior residual source. The earlier generic rank1 precheck is unnecessary because fixed r1/R<5/4 (and explicitly checked). The coarse j2 envelope is decreasing beyond z=2 and below REQ2, as checked for each tuple. All ranks enumerated exactly. Independently for every r2, the initial normalized trace interval is [−sqrt(r2/R),sqrt(r2/R)], enclosing all actual traces by trace/rank Cauchy; clamp refines using actual eta lower. This *continuous* trace slab is a superset of the former integer trace roots, not an approximation deleting possibilities. eta interval [0,1.696/R] or [0,.655/R] is outward rational. Rank intervals have width at most 1 unit at scale 10^9; rank metadata reconstruction by ceil(blo R) is exact since R<300, and rank axes are never split because minimum split width is 1000. Clamping preserves any actual rank point. All subsequent bisections are closed and cover parent box.

## 3. Necessary reverse lattice losses in old exact checker

The code starts from the audited m2D1 H6 source. Core interval functions, fU/fF, entropy lines, integer J loop, correlated trace constraints, and tree mechanics unchanged. New only: domain enumeration/configure, rank1 precheck, structural eta cap, receipt loop, and subtracting lower bounds on L1,L2 from unfiltered raw U1,U2.

Let ell=b1−b2≥0, δ_j=b_j−(1−eta). Rank drops nonincrease, so for j=1,2 and t≥1, b_{j+t}≥b_j−t ell. Reverse lattice propagation L_j≥L_{j+1}−Htop_{j+1}, with Htop_i≤(A0−b_i)/2, gives for fixed integer n≥1

L_j≥L_{j+n} + n δ_j/2 − ell n(n+1)/4.
Direct rational Gram two-log L_{j+n}≥ln2(b_{j+n}−A_{j+n}−eta_E)≥ln2(b_j−n ell−1). Therefore
L_j≥ln2(b_j−n ell−1)+nδ_j/2−ell n(n+1)/4.
Also L_j≥max(0,ln2(b_j−1)).

All rows valid at rank-zero endpoints by empty rank/determinant convention. Source takes max of zero/direct and n=1..20. It uses lower b_j/eta, upper ell, and outward signed ln2 products: positive terminal base uses ln2 lower; negative uses ln2 upper. Integer floors lower-bound each summand. Thus revLoss is a rigorous lower on actual L_j on each box. Separate U_j transfer formula divides by D_j, so subtract its own lower once from raw U_j, then ordinary entropy/top-energy constraints remain valid. fF unchanged as an independent filtered upper. No other lattice loss is added to the same U_j; no double counting. This simple propagation uses no optional gamma, no hidden optimization, no external approximate LP.

## 4. Exact receipts and scope

Hosted V8 completed all 107 forests, zero pending or tiny failures. D2: 30 cases, 2154 roots, 9406 visits, 3626 splits, hist [0,1556,177,537,402,0,0,0,3096,12]. D3: 77 cases, 8267 roots, 30273 visits, 11003 splits, hist [0,5487,697,2354,1230,0,0,0,9472,30]. Total 10,421 roots, 39,679 visits, 14,629 splits; all tree identities visits=roots+2 splits, hist sum=roots+splits asserted per tuple. Detailed receipt contains every exact case output. Native independent replay matched every field for all 107 cases.

This proves q34 saturation for all m≤2, all dimensions and all rank drops, by combining prior D≤0, m≤1, and m≤2,D=1 with these D2/D3 forests. Monotonicity in q extends to q≥34. The D2/D3 forests also prove the broader a=s, D=2/3 and corresponding absolute ||U||² cap class irrespective of m. This is a verified finite parameter subclass, not the full conjecture or a Lean theorem.

Replay with `node evidence/q34-m2-D23-reverse-forest.js`. Source SHA-256 `2e3c603daf65ddd210444c77773846f64bc993c219478de4b4b2ae6e666252c6`.
