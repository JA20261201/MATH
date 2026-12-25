# One more reserve unit for defective first transfer at q=32

JA20261201 and GPT · Computer-assisted written argument, not peer reviewed. This is not a full Lean formalization.

Use the same integral d=4,q=32 model and notation as [Directional-Defective-Any-Nullity](Directional-Defective-Any-Nullity.md). For arbitrary true kernel dimension s and arbitrary n, if E<16h and −4 is defective and H=h−s=5, then R=E−16s=79. This is only a necessary condition; existence at R=79 is not asserted. The earlier theorem leaves R=78,79; the argument below rules out 78.

## A second flag, on the output of the Gram operator

Let z be a unit −4 eigenvector in W=im X, W′=W∩z⊥, r=dim W≥2, t=r−1, D=R−16, v=||Uz||², u=||U||²_F, w=u−v and k=D−v. Thus v,w≥0, v+w≤D. Set x=||P_{W′}Xᵀz||² and B=[U;X].

* Since ⟨Xᵀz,z⟩=−4, ||Xᵀz||²≥16+x. The nuclear norm on W′ of the linear block 4[−U;Xᵀ] is ≤4√(t(k−x)): charge v+16+x to its omitted z-column.
* For the quadratic block BᵀB restricted to W′, split its output (the whole residual coordinate space) into the z-line and z⊥. The z⊥-output has nuclear norm ≤||B P_{z⊥}||_F ||B|_{W′}||_F≤k, because the omitted Bz contributes v+16 to the squared norm R in each factor.
* The z-output is a single row. Its norm is ≤||Uz|| ||U|_{W′}||_F+4||P_{W′}Xᵀz||≤√(vw)+4√x, since Xz=−4z. All inequalities are valid if U vanishes or if v=0.
* The triangle inequality and √t√(k−x)+√x≤√((t+1)k) then give
  ||T|_{W′}||_*≤4√(rk)+k+√(vw).

Hadamard on the z-column of T and AM–GM on the remaining t singular values, multiplied by the independent squared r-volume bound 16[(k−w)/t]^t for X from the original flag (requires R<16r), give

    vol_r(TX)² ≤ 16v(16+v+w) [(4√(rk)+k+√(vw))² (k−w) / t³]^t.

Unlike separately maximizing several unrelated factors, this estimate holds simultaneously at one actual (v,w). For H=5 the target is 2³²⁰.

## Exact finite certificate for R=78

Check r=1,…,389. For 354 ranks the previous directional theorem's squared cap is already <2³²⁰; the remaining 35 are exactly 86,…,120, where R<16r. The unfiltered estimate excludes all r≥390, so no nullity-dependent cap is needed. For each remaining rank start with the entire real square [0,D]². A box is represented by integer endpoints scaled by Q=2²⁰; this is NOT point sampling. Drop boxes with v_low+w_low≥D (outside or with k−w=0). At all other points of a box, put K=DQ−v_low in scaled coordinates and use
    A=4 ceil(sqrt(rKQ))+K+ceil(sqrt(v_high w_high)).
Both radicals are enclosed from above using integer isqrt and exact perfect-square detection. A whole box closes when
    16 v_high (16Q+v_high+w_high) [A²(K−w_low)]^t < 2^320 Q² (Q³ t³)^t.
Otherwise bisect a longest edge into two closed boxes. Thus the dyadic leaves cover the real rectangle, even its boundaries; the fixed scaling only limits possible subdivisions, with an explicit failure if no further split is possible. The run closed every box with strict inequality: 35 roots, 1,409 binary splits, 1,444 upper-certified leaves, 2,853 total nodes, zero unresolved, and in fact zero boxes were discarded as outside. This yields the announced R=78 contradiction.

To reproduce: put directional-one-root-audit.py and directional-row-split.py together and run the latter with standard Python 3. This is evidence for a conditional theorem, not a witness, formalized theorem or minimality result.

[Primary exact certificate](evidence/directional-row-split.py) ([receipt](evidence/directional-row-split.log)), [independent rational quadtree](evidence/row_split_audit.py) ([receipt](evidence/directional-row-split-independent.log)) 35 roots, 3,219 nodes, 2,423 leaves, 796 internal nodes, zero unresolved. The [translated row follow-up](Directional-Trace-Centered-Row.md) considers R=79.
