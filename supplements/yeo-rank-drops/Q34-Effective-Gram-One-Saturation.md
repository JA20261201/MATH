# q34 saturation for all effective Gram rank m<=1 (all dimensions and rank drops)

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

Complete theorem for the stated structural class, independently audited. Uses [q34 b1≤1.01](Q34-Rank-Ratio-101.md), [q35 ratio simulation](Precision-Resource-Interpolation.md), and fixed-case g0 forests only by exact normalized-domain reuse; final two new forests passed native and independent hosted replay. No unrestricted q34 claim.

As usual d=4, C=4I+A, E=||A||², s=dim ker C, a=algebraic multiplicity of −4, h=number of Smith factors of C divisible by 2^36 (including zeros), H=h−s, R=E−16s, r1=rank X=rank A−s, A=[−4I,U;0,X] in orthogonal kernel split. Let u be actual multiplicity of squared singular value 16 in AᵀA, set m=max(s−u,0). In Gram-Schur theorem notation u=s−k+z, k=rank U, F=ker U, z=dim ker(X_FᵀX_F−16I_F), so m=(k−z)_+. This proof assumes only m<=1, not k<=1. Goal E>=16h; then by usual Smith equivalence E>=16 times any feasible rank drop. Larger q follows from monotonicity of h.

## 1. Exact structural reduction

If m=0, strip s copies of 16 from the monic integral positive-root Gram polynomial (also strip all zero roots). Remaining squared singulars have integral nonzero product, so their trace minus degree is nonnegative by AMGM. That trace-minus-degree is R−r1; hence r1<=R and previously proved rank-bounded q34 class applies.

Suppose m=1 and r1>R, otherwise rank-bounded already. Write D=r1−R positive integer. Strip all s−1 exact Gram roots 16 (and zero roots), leaving a monic integral polynomial whose roots are strictly positive with trace minus degree
 W' = E−rank A−15(s−1)=15−D<=14.
At least one remaining root >=16 by minmax on K. More generally let a'=a−s+1>=1. The product of the top a' remaining Gram roots is >=16^{a'}: original top a product>=16^a by exterior spectral radius (−4 algebraic multiplicity a, no semisimplicity assumption). If the a'-th remaining root>=16 the claim immediate; otherwise all s−1 removed roots are among original top a, so divide out 16^{s−1}.

Use two-log scalar proof from earlier dimension-free surplus result. Put a0=1/(4 ln2)+1/4, c0=a0−1/2>0, β=a0+c0=1/(2 ln2), and for x>0, x!=1,
 G(x)=x−1−a0 ln x−c0 ln|x−1|,
 G(1)=0. G>=0: for x<1 it is convex with minimum 0 at 1/2; for x>1 use y=x−1 and ln(1+y)<=y, giving G>=(1−a0)y−c0 ln y>0. The integral stripped polynomial's nonzero values at 0 and (after removing x−1 roots) at1 imply Σ G(x)<=W'. For x>1, G(x)>x−1−β ln x. Tangent of exp at ln16 gives
 G(x)>13+(16−β)ln(x/16).
The identity constant13 follows β ln16=2. For 0<x<=1, RHS<0<=G (since (16−β)ln16>13). Summing over the top a' remaining roots yields ΣG>13 a'; other roots nonnegative. Thus W'>13 a'. Since integer W'<=14, necessarily a'=1 and W'=14. Therefore
 a=s, D=1, r1=R+1.
In particular this handles all a−s defects without assuming globally or locally orthogonal reducing Gram16 modes.

A second consequence is the cross-energy cap. Because each remaining root >=16 costs G>=G(16)>13, there is at most one such root λ=16+δ. On x>=16, G'(x)=1−a0/x−c0/(x−1)>.95, so W'=14 and ΣG<=14 imply δ<20/19. The top s squared singulars of A consist of λ and the s−1 exact 16 roots. Ky Fan variational sum applied to the K block of AAᵀ yields
 16s+||U||² = tr(P_K AAᵀ) <= Σ_{i<=s} σ_i(A)²=16s+δ.
Thus η=||U||²/R<=20/(19R), valid even if rank U>1. The exact certificate includes outward checks G(16)>13, derivative >.95, tangent RHS below zero at1.

## 2. All possible residual tuples, independent of s

If E>=16h already done; otherwise E<=16h−1 integral and H>0 (Schur E>=16s). R>0 since D=1. If R>=100 then b1=r1/R=1+1/R<=1.01 and use published clipped all-dimensional q34 class. Suppose R<100. The existing q35 resource simulation for q34 excludes R<=512H/33; equivalently surviving R>512H/33. Together integer R<=16H−1, R<=99, we get H<=6, H>=3. Enumerate:
 H=3: R=47, r1=48.
 H=4: R=63, r1=64.
 H=5: R=78,79, r1=79,80 respectively.
 H=6: R=94,95, r1=95,96 respectively.
This is finite parameter reduction regardless of s,h; not an assumption that previously fixed small-k theorem directly implies cases with larger h. We reuse the exact normalized forest domains, not just their final F_k statements.

## 3. Domain reuse, H=3,4,5

Every surviving instance has a=s (g=0), integer rank X=r1, rank X²=r2 and integer trace X=tr A+4s. Higher-power group restrictions for j1,j2 and exact interval certificate depend on R,H,r1,r2,trace and η, not s separately. The previous discrete forests cover exactly:
 - R47,H3,r1=48: previously published q34-k4 restricted forest covering r1<=48 (rootCount 17420, visits 30682, splits 6631; see [fourth-drop normalized proof](Q34-Fourth-Drop-Saturation.md)).
 - R63,H4,r1=64: [sixth-drop source](evidence/q34-k6-discrete-certificate.js), case E95,s2,H4, roots3607, visits9539, splits2966, zero pending.
 - R78,H5,r1=79 and R79,H5,r1=80: [seventh-drop source](evidence/q34-k7-discrete-certificate.js), cases E110/111,s2,H5, roots5420/5613, visits12140/15657, splits3360/5022, zero pending.
These are already published and native replayed. The displayed E,s are historical case metadata only; matrix dimension and s not used in the normalized box predicates. Current η<=20/(19R) is a subset of their original η<=1/5. All arithmetic uses H,R and common characteristic budgets under a=s. Thus these four tuple slices are covered with no extrapolation and no new runs.

## 4. Final two residual slices, H=6

Use the same audited exact integer-rank/trace checker predicates as [seventh-drop source](evidence/q34-k7-discrete-certificate.js). The new standalone source [new H6 exact source](evidence/q34-m1-H6-final.js) replaces case metadata by (R,H)=(94,6),(95,6), r1=R+1, and η interval [0,20/(19R)] justified in §1. Other domain prechecks unchanged: r2/R>1/2 from baseline, trace m integer with m²<=R r2, r2<=r1, exact rank intervals and all common-primary budget, joint entropy, filtered/unfiltered predicates with REQ1=34H·.6931/R, REQ2=32H·.6931/R. No new unvalidated analytic predicate in test(). Previous generic η=.2 bound works for R94 but not R95; it is explicitly replaced by the stronger mathematically proven structural bound, not omitted without justification. Local Gram/orbit prechecks unrelated to these slices removed, new exact scalar prechecks verify the elementary constants in §1.

Hosted exact run (same core predicates, narrower η, final source only cleaned dummy metadata and added assertions/prechecks):
{"R":94,"H":6,"rootCount":7828,"count":7828,"hist":[0,5330,291,682,1056,0,0,0,469,0],"left":0,"steps":0,"cache":54074,"pass":true}
{"R":95,"H":6,"rootCount":8059,"count":8059,"hist":[0,5132,329,764,1097,0,0,0,737,0],"left":0,"steps":0,"cache":122116,"pass":true}
Both have no subdivisions, roots all directly pruned by independent exact inequalities, zero pending, visits=roots and terminal histogram sums=roots. Final source asserts these exact counts. Native replay and independent hosted strict audit passed with identical proof-bearing counts and histograms; the final scalar prechecks add two log cache entries, so the final native cache sizes are 54076 and 122118. See the [native receipt](evidence/q34-m1-H6-final.log). There was also a wider η≤.2 R94-only successful exploratory run (18868 visits, 5520 splits); not necessary for final proof.

Together all six residual tuples excluded and m<=1 gives E>=16h at d4,q>=34 for arbitrary dimensions and h, regardless actual rank U if Gram multiplicity cancellation z recovers all but one mode. No full-domain q34 theorem or Lean claim.

Final source SHA-256 `cce53590341d86e2803217d2cd8fac9f2d16ffc8548a249834b115485809bb7b`. Replay with `node evidence/q34-m1-H6-final.js` in this supplement. Independent native and hosted replay matched all proof-bearing fields, and no unresolved roots remain.
