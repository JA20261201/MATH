# Capped exceptional-primary loss and composable Smith length

JA20261201 and GPT · 25 December 2026 · Written proof; not peer reviewed. No assertion of an unrestricted q32 or q33 solution.

For an integral square C=dI+A, d=2^b, work over the 2-local integers. For a finitely generated module M define H_t(M)=log₂|M/2^tM|, n_t(M)=H_t−H_{t−1}, and L(M)=H_{b+q}−H_b. Thus n_t counts free factors and finite cyclic factors of length at least t, and L sums n_t for b<t≤b+q. A full-length factor contributes q; a cyclic factor of exponent u contributes min(q,(u−b)_+).

## 1. The exceptional-primary charge

On the saturated generalized −d lattice S=ker_Q(C^n)∩Z^n, let B=C|S, a=rank S, g=dim_Q ker C. The quotient by S is free integral with induced nonsingular C′. Write F=Tor₂(coker B), with nonzero cyclic exponents u_j; include exponent zero up to a−g entries. Define
η_q(F)=Σ_j min(q,u_j),   D_q=q(a−g)−η_q(F)≥0.
Then, for any positive b,q,

    L(coker C) ≤ qg + L(coker C′) + η_q(F) = qa + L(coker C′) − D_q.           (1)

Proof. From the diagram of C on S and on the quotient there is an exact sequence 0→coker B→M=coker C→coker C′→0: injectivity on the right-hand lattice before taking cokernels ensures the first map is injective. On removing F from M the new kernel over the quotient coker C′ is free rank g over the 2-local integers. Therefore Tor(M/F) injects into coker C′, and L(M/F)≤qg+L(coker C′). Indeed for finite subgroups n_t is bounded under inclusion by the dimension of the order-2 socle of 2^{t−1}M. Free ranks contribute q each.

For a cyclic kernel of order 2^u in any quotient M→V, 2^{t−1}M surjects onto 2^{t−1}V with cyclic kernel (a subgroup of the original cyclic group). Taking mod 2 shows 0≤n_t(M)−n_t(V)≤1. Also 0≤H_t(M)−H_t(V)≤u, by reduction of the surjection mod 2^t. Hence L(M)−L(V)≤min(q,u). Successively quotient by the cyclic summands of F to obtain (1). More generally the same argument applies to any nested flag where the quotient lattice map is nonsingular. This is a filtered-length inequality, not a claim that the integral primary decomposition splits.

F must be computed on the *saturated* exceptional lattice; rational Jordan normal form alone cannot see it. For a single 2-by-2 block B with upper-right 2^j and zero diagonal, F has length j even though the rational Jordan type is constant. The credit at j=0 is q; at j≥q it is zero. A bound using L(F) instead of η_q(F) is false: with a cyclic order-2 kernel inside a cyclic order-2^{b+1} module and quotient of order 2^b, the gain is one although L(F)=0.

## 2. Heterogeneous SCCs: quotient estimates without exceptional semisimplicity

Apply (1) on each singular diagonal SCC of the integer support graph. For SCC i use subscript i on the preceding quantities; nonsingular blocks need no assumptions. If U_i is any **proved full capped quotient length** upper bound for L(coker C_i′), then

    L(coker C) ≤ Σ_sing (qa_i+U_i−D_{q,i}) + b Σ_nonsing E_i + b E_cross.    (2)

Here E_i is the squared Frobenius energy of A_i, E_cross that of all off-diagonal blocks. The nonsingular estimate and arbitrary-coupling inequality are [SCC composition, §1 and §3](SCC-Primary-Composition.md): projection of a kernel modulo 2^t loses an obstruction image, and the loss at b is at most b times the integral cross energy. No local bound on the number of factors at a *single* threshold replaces U_i. This permits averaging surpluses/deficits across actual blocks rather than requiring every block to pass separately.

For q≥bd² (or cap at any q₀≤q), qh≤L, hence the right of (2) being at most (q/d²)E suffices. At d=4 and q=32,33, the prior [norm-aware truncated torsion inequality](Norm-Aware-Truncated-Torsion.md), using all quotient factors capped at b+q, gives

    U_i=2J_i+κ_q X_i,      κ_q=c/(1+4α/q),  α=33/25,  c=(184/125)/ln 2.

J_i is the rational rank on the generalized zero primary and X_i the sum of squared absolute values of residual roots with even constant term (including multiplicity). The J coefficient is exactly (2+8α/q)/(1+4α/q)=2. The established inequality c<34/16 implies κ_q<2. Thus with R_i=E_i−16a_i, the explicit pooled sufficient condition is

    Σ_sing [2J_i+κ_q X_i−(q/16)R_i−D_{q,i}]
      ≤ (q/16−2)(Σ_nonsing E_i+E_cross).                                      (3)

All singular −4 blocks may be defective. For q32, each local E_i≥16a_i+J_i+X_i suffices; in particular local semisimplicity of zero or Gram invariance of the generalized zero primary suffices, independent of degree or defect at −4. For q33, each such block has further slack R_i/16, and the nonsingular and connecting pieces have slack 1/16 of their energies. More generally the pooled inequality retains D_{q,i}, and does not require a zero-primary condition. When a [kernel-layer certificate](Q32-Kernel-Layer-Curvature-Saturation.md) gives J_i−E_{0,i}≤2B_i and X_i+E_{0,i}≤R_i, one sufficient form of (3) is

    Σ_sing [4B_i−(2−κ_q)X_i−(q/16−2)R_i−D_{q,i}]
      ≤ (q/16−2)(Σ_nonsing E_i+E_cross).

One may replace 2B_i by the proven smaller actual or index-corrected bound, without spending it twice. At other bases where the norm-aware ideal coefficient c≤b+2bα/d² holds, the same argument at q=bd² gives U_i≤b(J_i+X_i) under the corresponding established norm estimate. Thus the earlier local SCC sufficient class at ideal cutoff needs no local semisimplicity at −d. Compare the different condition in [valuation residual blocks](Valuation-Residual-Block-Criterion.md), which uses a single **untruncated** determinant bound; (2) takes a full capped quotient bound, with arbitrary even orbit degrees at the listed previously certified bases.

## 3. Defective exceptional directions and the q33 joint inequality

Specialize again to d=4, q=33. On a weak singular component take G to include all quotient factors capped at 2^35 and put L′=log₂|4G|=L(coker C′). The norm-group inequalities for arbitrary capped G give L′≤2J+V and α₂≥(2/33)(L′−2J); see [norm-aware groups](Norm-Aware-Truncated-Torsion.md). The [angular cancellation](Norm-Orbit-Transfer.md) therefore gives J+B_spec≥L′/2 by the same linear inequality used for L′=33H. Here B_spec uses only the compatible residual log/radial budget G₀. From (1), 33h≤33a+L′−D₃₃, so, in the notation of the [joint support–orbit inequality](Joint-Support-Orbit-Q33.md),

    T e+2(p−1) ≥ 16.5T a + T(J+B_spec) ≥ 16.5T h + (T/2)D₃₃.                (4)

When h≤a the last implication also holds: simply use the same full-quotient inequality and (1), not a homocyclic selection of h−a generators. In a mixed component h>g>0 combine with the prior normalized cofactor, adding the exact gain (1−α_f)T D₃₃/4 to the right of its equation (3), where α_f=log₄(5/4), distinct from the norm coefficient α. On pure/nonsingular components the old affine bound still holds, so these positive mixed-component gains may be summed along with the previous affine bound (without claiming the *same extra term* for pure components). They do not reuse any Gram resultant, but cannot uncritically be added to the previous generator-localized homocyclic gain, which used a different group.

The uncorrected pointwise loss of at most a on passing to the quotient and ordinary modular obstruction are earlier ingredients; the new resource is the capped *actual* torsion charge of the removed generalized exceptional primary, and transferring full length with that credit to both coupled SCCs and the joint estimate. The graph, spectral and module results here are ordinary mathematics, not fully Lean formalized.

## 4. A separate free-lattice gluing credit (also at a=g)

In (1) write K for the image of Tor(M/F) in G′=(coker C′)₂; this is Tor(M)/F. The finite quotient P=G′/K identifies with M_free/image((coker B)_free), because the map of coker B modulo its torsion into M_free is injective and has full rank g. Thus P has at most g generators. Its 2-exponents can be obtained *before* recomputing the Smith form of the original C: choose columns W forming a primitive basis of the integral left kernel of C, and integral columns U lifting a basis of the free quotient of coker B in S. Then v↦Wᵀv is a surjection onto an integral rank-g lattice Z^g (extend primitive W to an integral unimodular basis and dualize), with kernel the saturation of im C, hence induces an isomorphism on the free cokernel. Therefore P is the 2-primary part of coker(WᵀU). When a=g, U is just a primitive basis of the right kernel. In particular if g=1, P has order 2^ν₂(|w·u|).

Put M₀=b+q and let p_j,v′_j be the descending cyclic exponents of P,G′ padded by zero. An extra nonnegative loss, entirely independent of the finite exception summands, is

    Ω = max(0, Σ_j(p_j−b)_+ − Σ_j min(p_j,(v′_j−M₀)_+)).

To prove it, define I_t=log₂[2^t G′:2^t K]. Multiplication by 2 gives surjections between the successive index groups, so I_t is nonincreasing. The identity L(G′)−L(K)=I_b−I_{M₀} follows from telescoping the logs of the d-multiples. The index group at b surjects onto 2^b P; the one at M₀ is a common quotient of P (by multiplication) and 2^{M₀}G′. Sorted exponents of a finite abelian 2-group quotient cannot be larger coordinatewise (apply the threshold factor counts). These facts imply L(G′)−L(K)≥Ω. In the derivation of (1) substitute L(K)≤L(G′)−Ω; thus (1)–(4) all retain D_q+Ω in place of D_q. No extra generator-localized group gain is assumed in this substitution. When the exponent of G′ is at most 2^{M₀}, the second sum vanishes. Otherwise it charges only the largest g relevant headroom factors, not the entire group.

A small genuinely strongly connected example at d=4 is C=[[2,3],[4,6]], A=C−4I=[[-2,3],[4,2]], E=33. Here a=g=1, primitive right and left kernel vectors u=(3,−2), w=(2,−1), so |w·u|=8. The residual quotient G′ has order 8 (its single rational eigenvalue for C′ is the trace 8); Tor(coker C)=0 from gcd(entries)=1. At q=33, D=0 but Ω=1 exactly recovers the one residual bit: L(C)=33, L(G′)=1, and (1) with both corrections is equality. This exhibits relevance of gluing even for semisimple exceptional eigenvalue, not a counterexample to saturation.


## 5. A density screen that actually composes (d=4, q=33)

Define the *effective count* h_* = L(coker C)/33, usually nonintegral; it includes the entire capped length profile, not only the top 35-bit threshold. On one weak singular integer support component let ℓ=33(h_*−g) be the finite tail length. For each finite Smith exponent v,

    v ≥ (35/33) min(33,(v−2)_+).

Hence ν₂Δ≥35(h_*−g) for the product Δ of nonzero Smith factors, exactly the input needed in the FIRST [normalized cofactor](Normalized-Null-Cofactor.md) bound (its proof bounds Δ above by a fixed nonzero minor, independently of a choice of factors). If ℓ>0, the first bound gives e≥17.5h_*−16.5g−1+(1−α_f)p+α_f K. Meanwhile (4), with its first inequality derived from the full quotient length, holds with h_* in place of h. Inserting the [verified forest value](Forest-Low-Block-Repayment.md) K≥(5+11/67)g+1 gives

    W(e−16h_*) ≥ V h_* − B g + (1−α_f)T(D₃₃+Ω)/4,
    W=1+(1−α_f)T/2,    V=1.5+(1−α_f)T/4,    B=16.5−(5+11/67)α_f.         (5)

If ℓ=0, L=33g≤(33/16)e by Schur and the density screen below also holds, without needing the extra credit in (5). The numerical certificate for the [joint comparison](Joint-Support-Orbit-Q33.md) gives B/V<3.965. Therefore any singular weak component with e≥63.44g satisfies L≤(33/16)e: otherwise h_*>e/16≥3.965g and (5) is contradictory. This conclusion has no hypothesis on individual large finite Smith factors, semisimplicity, or orbit structure. It transfers to arbitrary SCC coupling: each singular diagonal strong block is also weakly connected, and any passing it can be budgeted at L_i≤(33/16)e_i alongside any different valid local certificate for the remaining singular blocks. The connecting energy is charged at 2 per unit, strictly less than 33/16. In particular arbitrary coupling of singular diagonal SCCs satisfying e_i≥63.44g_i is covered along with all nonsingular blocks, even if the overall h/g is below 3.965. Contrapositively some singular diagonal SCC with e_i<63.44g_i and no valid compensating local certificate is necessary for a counterexample. For g_i=1 only e_i≤63 needs further attention in this **total-length method**. Knowing that every original fixed-count instance with local g_i=1 passes the top threshold would not by itself prove composability below that energy.

If desired a single weaker *global full-length* estimate across disjoint weak components follows by taking slopes into account: on singular weak components the no-credit affine bound reads e≥(16+V/W)h_*−(B/W)g, including ℓ=0 by Schur (B>V). On nonsingular weak components only e≥16.5h_* is used, not the pointwise integer-factor nonsingular ceiling of 17. Since V/W>.5, summing gives E≥16.5h_*−(B/W)g; for h_*>2(B/W)g this gives E>16h_* (2B/W<5.308). It would be incorrect to simply sum (5) with the larger slope on every nonsingular block. The separate local 63.44 screen is stronger in that setting.


## Exact finite regression

[Independent integer-arithmetic control source](evidence/exceptional-primary-capped-length.py) and [native receipt](evidence/exceptional-primary-capped-length.log): 1,200 triangular integer matrices, 747 with defective exceptional primary, at five precision pairs including d=4/q=32 and q=33. Their Smith valuations were determined from exact minors; 6,000 length comparisons passed. The upper bound without the separate gluing credit was attained 1,709 times, and the credit D was positive in 3,058 tests. Replacing η by the exceptional group's own b-shifted length fails in 250 tests. The strongly connected gluing example in §4 is checked directly in that proof. These are finite regression tests, not evidence of universal sharpness or of an unrestricted theorem.

**Companion result.** The [single-null SCC proof](Single-Null-SCC-Ideal.md) settles even the ideal q32 case for every singular diagonal SCC of geometric nullity one, using a separate retained Gram determinant argument. The present method continues to give independent sufficient criteria for local higher nullity.
