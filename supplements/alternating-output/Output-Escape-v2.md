# Output escape for alternating tensors: a flattening obstruction at mixed precision

**JA20261201 and GPT · 30 December 2026.**

**Written research note; not peer reviewed; no priority claim.** Edition 2, independently cross-checked after the first proof. Research model: JA20261201/MATH, commit `8746506d010388153fc7d880f8e5310f402e0250`, `Conics-and-Two-Error-Rank-v1.1.tex`, Sections 3–5. The earlier work treats smooth Pfaffian conics in format 4×4×3 after fixed scaling. The result here instead uses a different all-output flattening obstruction in arbitrary dimension, and four-output examples without scaling. It is related to arithmetic tensor geometry and the prior alternating-tensor/conic work; we make no independent priority claim. All heights of the integer repair tensor B are allowed. Nothing here supplies an algorithm for rational points.

## 1. The three-flattening theorem

Let V=Q^d, W=Q^m, d≥2, and let T:V×V→W have integral coordinates and be alternating. Suppose

* T(u,v)=0 for rational u,v only if u,v are linearly dependent;
* the span of the values of T has dimension at least d.

Let P,Q be positive integers, B and D integral tensors, and set

    X = D + PT + PQB = PA,
    A = T + QB + E,     D = PE,
    H = ||T||_F,   C = ||D||_F,   g = gcd(P,Q).

**Theorem.** If

    P > (C/√d)^d,
    g > max_{0≤s<d} (C/√s)^s (H/√(d−s))^(d−s),     (1)

where a zero exponent contributes 1, then at least one of the three matrix unfoldings of X has rank ≥d. In particular the complex border rank of A and ordinary CP ranks over Q,R,C are ≥d. A simpler sufficient condition is

    g > ((C²+H²)/d)^(d/2).                            (2)

(2) implies both inequalities of (1), by weighted AM–GM and P≥g. The theorem makes no border-rank, symmetry or decomposability assumption on the residual; **no Strassen equation is required**.

### 1.1 Integer lowest-coefficient extraction

Suppose all three unfoldings of X have rank <d. For each unfolding, use the same letters D,T,B for its matrices. All d-minors of D are divisible by P since X≡D mod P; each has absolute value ≤(C/√d)^d by the Frobenius determinant bound (product of singular values bounded by their squared mean). Hence rank D=s<d.

For any square d-submatrix, write f(z)=det(D_I+z T_I). Set k=d−s. The coefficients below degree k vanish identically with respect to arbitrary directions: in each determinant summand contributing to one of these coefficients more than s columns come from D_I. Consequently the actual zero determinant of D_I+P(T_I+QB_I) can be divided by P^k **before** taking any modulus. The degree-k coefficient is divisible by g, because its direction T_I+QB_I is congruent to T_I mod Q, and all higher powers of P vanish modulo g. Thus g divides [z^k]f(z). This uses no bound on B.

If rank D_I<s, the coefficient is zero. Otherwise perform real orthogonal left/right changes on D_I to diagonalize its s nonzero singular values. Since determinants change only by a sign, the coefficient is their product times the determinant of the bottom k×k block of the transformed T_I. Its absolute value is at most

    (C/√s)^s (H/√k)^k.

Here the singular values' product is bounded by their squared mean, and the orthogonal changes preserve the Frobenius norm. Strict inequality (1) forces every such integer coefficient to be zero.

This vanishing is invariant under arbitrary rational row/column basis changes, by Cauchy–Binet applied to the polynomial matrix. In rational bases putting D into a rectangular rank-s pivot block diag(I_s,0), the degree-k coefficients of d-minors containing that pivot are the maximal k-minors of the lower-right block of T. In invariant terms:

    rank(ker D → coker D induced by T) < d−s.          (3)

If either dimension of the latter map is less than k the assertion holds automatically. All congruences and bounds were proved in original integral coordinates; only the rational identity is transferred through basis changes.

### 1.2 Simultaneous lifts in both inputs

For the first input unfolding D_1:V→Hom(V,W) with rank s≤d−1, (3) and dim ker D_1=d−s give nonzero rational u and rational α with

    D(u,−)=0,     T(u,−)=D(α,−).

For the second input unfolding perform the same construction. In particular if z belongs to its nonzero kernel then T(u,z)=D(α,z)=0, so z∈Qu. The other input lift similarly forces the first input kernel to lie in that same line. Both input kernels therefore equal Qu and both ranks equal d−1. After rescaling the second lift there is β with

    D(−,β)=T(−,u)=−F,     D(α,−)=T(u,−)=F.           (4)

Here F:V→W has kernel Qu and rank d−1 by the rational zero-pair hypothesis. Its image lies in W0:=span im D, whose dimension is at most d−1 by the output flattening. Thus W0=im F and dim W0=d−1.

### 1.3 The output tangent: one symmetric slice suffices

For the output unfolding D:V⊗V→W, (3) now has k=1, so the induced map ker D→coker D is zero. Equivalently, with π:W→W/W0 there is a rational linear L:W0→W/W0 satisfying

    π T = L ∘ D.                                     (5)

Compute D(α,β) using (4): F(β)=−F(α). Hence α+β∈Qu, and because Qu is the second input kernel, D(−,α)=−D(−,β)=F=D(α,−). We do not assert α=−β as actual chosen representatives.

Using (5) on this single slice gives πT(α,x)=LF(x)=πT(x,α). Alternatingness gives the negative equality, so LF(x)=0 in characteristic zero. Since F surjects onto W0, L=0. Equation (5) forces the image of T into W0, contradicting its dimension ≥d. This proves (1) and (2).

Neither a tensor-rank commutation identity nor a claim of symmetry of the entire residual D is necessary. In fact the proof applies to every candidate X whose three flattenings all have rank <d, even if X itself has high ordinary and border tensor rank.

### 1.4 Precision consequences

For fixed T, matched P=Q and relative error ε=||E||_F/H, a rank<d candidate must satisfy

    Q ≤ ((Q² ε² H²+H²)/d)^(d/2).

In particular ε=Ω_T(Q^(−1+1/d)). For dyadic P,Q and ε≤1/Q, if P≤Q then gcd(P,Q)=P, C≤H, so (2) bounds P by a constant depending only on T,d. At large Q this forces integral D=0. Then a nonzero d-minor of the output unfolding of T would be divisible by Q, because A=T+QB has output rank <d. This is impossible for large Q. Hence eventually P>Q and gcd(P,Q)=Q, and (2) implies P=Ω_T(Q^(1+1/d)). These are only necessary precision scales.

## 2. Four outputs: an explicit non-square family

Let t≥2 be a nonsquare integer, V=Q^4, and use coordinate covectors e0,e1,e2,e3. Define four output slices by

    A1=e0∧e1,   A2=e2∧e3,
    A3=(e2−e0)∧(e3−e1),
    A4=(e2−t e1)∧(e3−e0).

The mixed-coordinate supports of A3 and A4 are disjoint nonempty, so these slices are independent. Write p_ij=u_i v_j−u_j v_i. A zero pair for all four forms has

    p01=p23=0,     p12=p03,     p02=t p13.

The Plücker identity p01 p23−p02 p13+p03 p12=0 gives p03²=t p13². Since t is not a rational square, all p_ij vanish and u,v are dependent. Geometrically the four kernel planes are two coordinate planes, graph(I), and graph([[0,t],[1,0]]). They have two common real transversals but no rational common transversal. No converse rank claim is made for square t.

Use the exact simple-tensor identity

    (a−Qb)⊗(a+Qb) = a⊗a + Q(a∧b) − Q² b⊗b.

For the four wedges choose respectively

    (e0,e1), (e2,e3), (e2−e0,e3−e1), (e3−e0,t e1−e2).

The resulting X has rational ordinary rank ≤4 for every positive integer Q, D,B integral, ||D||²=10, ||T||²=16+4t². Therefore for matched precision

    Q > (t² + 13/2)^2                                 (6)

the minimum ranks under residual constraint ||QE||²≤10, both complex border and ordinary over Q,R,C, are exactly four. Since t≥2, energy ten also obeys the original unscaled relative-error constraint ||E||≤||T||/Q, and (6) proves exactness for the stricter energy-ten budget. For the original energy budget C≤H use (2) instead, i.e. Q>(8+2t²)^2. Neither gate is asserted sharp.

## 3. The t=2 low precision theorem

For t=2 there is an improved four-term upper witness with residual energy eight. Use the four simple matrices from the identity with wedges

    (e1,−e0), (e2,e3), (e2−e0,e3−e1), (e2−e1,2e3−e0).

If these matrices are R1,R2,R3,R4, set the four output slices of X to R1,R2,R3,R4−R1−R2. The wedge in the last term before output transformation is A4+A1+A2. Thus the coefficients D,T,B are integral with

    ||D||²=8,      ||T||²=32,      ||B||²=23.

The output rank is exactly four for every Q because the anti-symmetric parts of the four slices are 2Q A_i, which are independent. Hence this X, and its scaled A, have ordinary rational rank and complex border rank exactly four.

**Low-gate theorem.** If 8 divides gcd(P,Q) and ||D||²≤8, at least one unfolding of X=D+PT+PQB has rank at least four. Consequently for P=Q and the *energy-eight budget* the minimum ordinary rational, real, complex and complex border ranks are exactly four for all positive multiples of eight. This does **not** claim rank four at Q=8 for the weaker original energy-32 budget.

### 3.1 Residual ranks and congruences

Assume all three X unfoldings rank ≤3. The four-minors of each D unfolding are all divisible by P and bounded in absolute value by (8/4)^2=4, so vanish. Choose a primitive integer vector x in the kernel of X's first input unfolding. Then D(x,−)/P is integral and congruent to −T(x,−) modulo 4.

The zero-pair identity in §2 works also modulo four. Since p03²=2 p13² mod 4, both p03,p13 are even, and so are all p_ij. In particular if T(x,y)=0 mod 4 then x,y are dependent mod 2. If the matrix D(x,−) had rank ≤2, its saturated integral kernel would have rank ≥2 and hence mod-2 image dimension ≥2 (a saturated sublattice is a direct summand). This produces a vector y independent of primitive x mod 2 contradicting the preceding congruence. Thus D(x,−) has rank ≥3, giving second-input and output ranks ≥3 for D. The reverse input argument gives first-input rank ≥3. All three are exactly three.

For any of the three D unfoldings, the degree-one coefficient of each 4-minor in direction T is divisible by 8, by the same integer extraction in §1.1 without its magnitude hypothesis.

### 3.2 Seven possible residual kernel lines

Let M be the 16×4 first-input unfolding of D, of rank three, with n nonzero rows (3≤n≤8). For each independent triple of its rows, their signed 3-minors give a nonzero vector b in the one-dimensional rational kernel, with integer coordinates. The sum of ||b||² over all row triples is the third elementary symmetric function of eigenvalues of MᵗM, i.e. the product of the three nonzero squared singular values. It is at most (8/3)^3<19, hence ≤18 as an integer. A rank-three matrix with n nonzero rows has at least n−2 independent triples: choose any basis triple, and replace one of its rows by each other nonzero row (at least one basis coordinate is nonzero). Therefore choose a nonzero cofactor vector b with ||b||²≤18/(n−2).

For every zero row of M, the 4-minor combining it with the chosen triple has degree-one coefficient equal up to sign to that component of the contraction T(b,−). It vanishes modulo eight. Thus the count of contraction entries nonzero modulo eight is ≤n; when n=3, output rank three forces the three nonzero M rows to lie in distinct output slices, so each slice of the contraction has at most one such entry. In coordinates b=(a,b',c,d'),

    T(b,−) rows =
    (−b',a,0,0);
    (0,0,−d',c);
    (d'−b',a−c,b'−d',c−a);
    (2b'−c,2(d'−a),a−d',c−2b').

The finite function lines() in check_low_gate.py enumerates exactly these cofactor constraints, using n=3,...,8, b in [−floor√(18/(n−2)),floor√(18/(n−2))]^4. It first verifies n≥5 and that every contraction entry then has absolute value <8. Thus the support of T(b,−) is contained in the nonzero-row support of M. Let v be the primitive representative of b up to sign, k=|supp(v)|. The rows of M span v^⊥; their restrictions to supp(v) span a space of dimension k−1, so ≥k−1 rows each have ≥2 nonzero entries. Therefore total energy≥n+k−1. The script verifies that the only surviving primitive lines are

    e0, e1, e2, e3, e0+e2, e1+e3, e0+e3.

All these checks use small bounded integer vectors, not approximant heights.

### 3.3 The two residual kernels coincide

Take primitive y in the kernel of X's second input unfolding. Since D(v,−)=0, the zero X(v,y) implies T(v,y)=0 modulo Q and hence modulo eight. A coordinate of v is odd. The mod-four zero-pair property proves y≡v mod 2 (y primitive). Applying it again to (v,(y−v)/2) gives y≡λ v mod4 with λ odd. Since X(−,y)=0, D(−,y)≡0 mod4, hence D(−,v)≡0 mod4. Each component of that contraction has magnitude at most √8||v||≤4. Equality at magnitude four requires all energy to lie on one fiber, forcing output rank at most one, impossible. Therefore D(−,v)=0, so both residual kernels equal Qv.

Applying the cofactor argument of §3.2 to the second input now also proves the containment of the support of T(−,v) in its nonzero rows. Indeed it independently produces a nonzero cofactor vector satisfying the same norm, coverage and small-coordinate bounds (alternatingness changes sign only), and its primitive line is v. Support containment is independent of the nonzero scalar multiplying v.

### 3.4 A vanishing residual slice

For each of the seven v, T(v,−) has exactly one zero output row m. The other three rows, restricted to the three coordinates different from a chosen pivot p with v_p=1, have determinant of magnitude 1 or 2 (checked exactly in the script). Choose a primitive integer kernel z of X's output unfolding, transposed. Since D(v,−)=0, the relation zX(v,−)=0 implies zT(v,−)≡0 mod8. Inverting the 3×3 minor by its adjugate shows z_i divisible by four for all i≠m. By primitivity z_m is odd. The relation zD≡0 mod8 now forces D_m≡0 mod4. Every coordinate of D has magnitude ≤√8<4. Hence D_m=0. The three remaining residual slices are independent, since the output unfolding has rank three.

### 3.5 Exhaustive integer endgame (independent, exact, reproducible)

At this point one can finish using only 27 bounded residual coefficients. For transparency, we give an independently implemented finite certificate that replaces a longer case-by-case proof. Its checks are implications of the geometry, not tests on sample approximants.

Take basis vectors v and e_j (j≠p), an integral unimodular basis because v_p=1. Since the two residual kernels equal Qv, the active three residual slices are completely determined by their 3×3 compressions U_i in the three free coordinate directions. Their expansion back into four-space uses the dual covectors e_j*−v_j e_p*, which in the seven cases are pairwise orthogonal (at most one v_j≠0 off pivot) and have squared lengths w_j=1+v_j². Thus their exact original integer Frobenius energy is

    sum_i sum_{j,k} w_j w_k (U_i)_{jk}² ≤8.

Write h_i for T(v,−) in the same three free coordinates. Support containment in the two input unfoldings implies every nonzero index of h_i must occur both as a nonzero row and as a nonzero column of U_i. This follows since the deleted coordinate row/column, for v with two nonzero coordinates, is ±a duplicate of one retained row/column; for a coordinate v it is zero. The three output slices must be independent.

Write A_m for the missing slice of T compressed to free coordinates. There are three necessary modular tests:

1. All 4-minors of the 9×4 matrix with columns vec(U_i) and vec(A_m) must be 0 mod8. This is the degree-one output coefficient after the zero slice is used.
2. All 4-minors of the first-input matrix with rows indexed by the three active slices and free second coordinates, first three columns from U_i, fourth column h_i, must be 0 mod8.
3. The analogous transposed-input matrix (using −h_i in the fourth column) must satisfy the same.

These follow by an integral unimodular basis change in the input spaces, then selecting minors. Congruence of degree-one coefficients is preserved by Cauchy–Binet. Conversely we need no sufficiency claim: these necessary conditions alone yield contradiction.

For a coordinate v the output test 1 can be replaced by exact inclusion A_m∈span{U_i}: ||A_m||²=2, and the sum of squares of the 4-minors of [vec(U_i),vec(A_m)] is ≤(8/3)^3·2<64 by a Gram determinant bound. Since all minors are divisible by 8, all are zero. The script checks this inclusion via projection off A_m, then requires rank three. Noncoordinate cases use the actual modular test directly.

The script enumerates each U_i with entries in {0,±1,±2} (energy eight excludes larger integers); enumerates support masks and magnitudes and signs, exact weighted energy, and required rows/columns. It combines the three lists with total energy ≤8; global sign on the three residuals preserves all tests, so it selects the first nonzero coefficient of its first active slice positive. All determinant calculations use integers; independence uses rational Gaussian elimination. No numerical tolerance, paid API, external solver or model call is used.

Results:

| primitive residual kernel | candidate triples (global sign normalized) | valid output + rank three | also first-input congruences | all three tests |
|---|---:|---:|---:|---:|
| e0 | 2,343,808 | 15,328 | 34 | 0 |
| e1 | 2,343,808 | 15,328 | 4 | 0 |
| e2 | 2,343,808 | 15,328 | 276 | 0 |
| e3 | 2,343,808 | 15,328 | 62 | 0 |
| e0+e2 | 1,632 | 0 | 0 | 0 |
| e1+e3 | 1,632 | 0 | 0 | 0 |
| e0+e3 | 1,632 | 0 | 0 | 0 |

Thus the low-gate theorem follows by a finite exact certificate with rigorously reduced, provably exhaustive search space. Unlike §1 this proof's presented endgame is computer-assisted; the full theorem is not formalized in Lean.

For reproduction, execute `python3 check_low_gate.py` with Python ≥3.10. It also independently checks the improved upper identity, all coefficients, norms, and output rank at six test precision values. The upper identity itself is polynomial and valid at all positive integers.

## 4. General unscaled wedge construction and a dimension-uniform example

A useful consequence of §1 is an exact matched criterion. Suppose W=Q^d and all d independent integral output slices are individually decomposable 2-forms, with no common rational isotropic 2-plane. For a nonzero such slice M, its rational support plane has a saturated rank-two lattice in (Z^d)^*. Extend a basis a,b of this sublattice to a unimodular ambient basis. Then M=k a∧b, for some nonzero integer k. In the lattice generated by a,kb choose a shortest nonzero vector v, necessarily primitive there, and an oriented complementary u such that |〈u,v〉|≤||v||²/2 (shift by a multiple of v). Then ||u||≥||v|| and area²≥3||v||⁴/4, so ||v||⁴≤(2/3)||M||_F². The one-simple-tensor identity from §2, with the shorter basis vector as the unscaled factor, yields one term in each output and residual squared norm ≤(2/3)||T||². For C≤H the lower bound of §1 applies at sufficiently large matched Q, giving minimum ordinary rational, real, complex and border ranks exactly d at the original unscaled integral target. No converse is asserted if a common rational isotropic plane exists.

For a dimension-uniform test, let V consist of polynomials of degree ≤d−1 with d≥3. The Wronskian T(f,g)=fg'−f'g is integral in monomial coordinates and a zero pair implies proportionality by the fact that the constants of the usual derivation on Q(x) are Q. Its output span is all polynomials of degree ≤2d−4, hence dimension 2d−3: for each k≤2d−4 choose i<j≤d−1 with i+j−1=k. Equation (2) gives matched rank ≥d, beyond the one-output-matrix two-error lower scale ceil((2d−3)/2)=d−1. This is not an assertion of exactness for d>3. An upper bound 2d−3 in output coordinates given by evaluation at distinct integer nodes follows by the same reduced-lattice wedge construction applied to the value and derivative covectors at each node; fixed rational interpolation back to coefficient coordinates may change the exact unscaled error budget.

## 5. Verification boundaries

* General theorem: written proof with independent review; no Strassen commutation or height limit required.
* Four-output family upper and low-energy t=2 upper: explicit rational constructions; exact coefficient and rank checks in independent scripts.
* Low-gate theorem: written graph-free integer reductions plus exhaustive finite certificate over a 27-entry weighted residual, tested in original exact arithmetic. The finite checker is not an end-to-end Lean proof.
* [Lean 4.37.1](../../lean/AlternatingOutputEscapeV2.lean) checks only the new algebraic endpoint: deriving the equal slice from the two lifts and annihilating the quotient. The dimension bounds, extraction and all concrete arithmetic reductions are not yet formalized.
* No general unrestricted tensor-rank solver, no arbitrary theorem on rational points, no claim of external peer review or priority. The previously published Conics 4×4×3 theorem is not superseded by an assertion about that format; the output hypothesis excludes it.

Both proof routes use the same pinned repository model; edition 2 sharpens the earlier independent output-escape note. The older version and its checksum remain unchanged.

## References and scope comparison

1. OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md), December 11, 2026. The model allows both norm-small and arithmetically divisible errors, but its stated asymptotic geometric wire-cost problem is not the single-copy CP-rank problem studied here.
2. OpenAI, [Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/README.md), December 14, 2026. The comparison concerns all finite places and Archimedean coordinate cost; no equivalence to our theorem is claimed.
3. JA20261201/MATH, [Conics and Two-Error Rank, v1.1](https://github.com/JA20261201/MATH/blob/8746506d010388153fc7d880f8e5310f402e0250/Conics-and-Two-Error-Rank-v1.1.tex), pinned version. We retain its arithmetic model and elementary input-lift strategy, while avoiding the earlier slice-commutation route and introducing the output image dimension condition.
4. A related bibliographic pointer is Pullagurla, December 14, 2026, Zenodo DOI [10.5281/zenodo.25181257](https://doi.org/10.5281/zenodo.25181257), reported as computer-assisted work on two-error ordinary rank and simultaneous cuts in the bibliography of [Low-rank approximation of diagonal tensors modulo powers of two](https://hexagonmath.org/2612.02380v1). The Zenodo record itself could not be retrieved during this review, so a detailed theorem-level comparison remains to be made. Neither this pointer nor the examples above establish priority.
