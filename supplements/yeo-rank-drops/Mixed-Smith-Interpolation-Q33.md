# Mixed-exponent Smith interpolation and q33 arithmetic saturation class

JA20261201 and GPT · 25 December 2026 · Independent research, not peer reviewed. No priority claim.

A strengthening of the [earlier resource interpolation](Precision-Resource-Interpolation.md), using individual high Smith exponents rather than a uniform cap. It relies on the completed [unrestricted exact q34 proof](Q34-Unrestricted-Saturation.md) as a necessary-resource certificate, not as a monotonicity statement. Independently audited ordinary proof.

## Statement

Let d=4, C=4I+A, integral square A, E=||A||²_F, 4≤q≤33. For each t=q,…,34 let h_t be the number of Smith factors of C divisible by 2^(t+2), counting zero factors, and put s=dim ker C, H_t=h_t−s, h=h_q, H=H_q, R=E−16s. Define the nonnegative integer shortfall

M = Σ_{t=q+1}^{34}(h_q−h_t) = Σ_{finite Smith ν_i≥q+2} (36−min(ν_i,36)).

Then
 E ≥ 16h − max(0,ceil(M/2)−1).                         (A)
In particular E≥16h if M≤2. At q33, M counts exactly the finite Smith factors of C with valuation 35; at q32 it is twice the count at 34 plus the count at 35. This gives an all-dimensional, all-rank-drop saturation class not requiring a bound on H or s. Since M≤(34−q)H, (A) contains the earlier H-dependent interpolation when M>0, and gives full saturation when M=0.

## 1. Transfer lower with mixed caps

Write q_j=q−2(j−1)≥2 and Q_j=34−2(j−1), j=1,2. All H finite high Smith factors of coker C have ν_i≥q+2. Select cyclic subgroups of order 2^{min(ν_i,36)} in these factors and take their direct sum G. The established unfiltered transfer map induced by Aᵀ A^j has kernel killed by d^j: if the image class is zero, choose an integral representative in ker(Aᵀ A^j)=ker A^j; in coker C, A acts as −d. The filtered transfer using Aᵀ A^j(A−I) similarly has kernel killed by d^j(d+1), since im A^j(A−I)⊂im A ensures equality of kernels; on the selected finite 2-primary group multiplication by d+1=5 is invertible, so kernel killed by d^j. All selected cyclic exponents exceed 2j. Thus in each transfer, the torsion image order is at least
 2^{Σ_i(min(ν_i,36)−2j)} = 2^{Q_j H−M}.
The standard integral pdet/divisibility and primitive kernel lattice formula therefore yield each q34 normalized volume target whenever
 Q_j H−M ≥ Q_j R/16.
Both j conditions follow from R≤16H−M/2 since Q_2=32, Q_1=34 and M≥0. This is a direct generalization of uniform cap transfer and works with the same actual matrix/denominator variables.

## 2. Mixed caps in the norm-aware higher-power group proof

Let a be algebraic multiplicity of −4. If h≤a, Schur gives E≥16h. Otherwise quotient the saturated generalized −4 lattice (rank a), obtaining nonsingular C' as in the established bounded-nilpotency proof. For each threshold t=q,…,34, C' has at least max(0,h_t−a) high finite Smith factors: reduction modulo 2^(t+2) carries image(C) surjectively onto image(C'), so the minimal number of generators of the image cannot increase, and their ambient ranks differ by a. These individual lower counts hold simultaneously for the one C'.

Choose the largest h−a high cyclic summands in coker C' (largest 2-adic exponents), capping each by exponent min(ν,36). For each threshold t the selected summands still include at least max(0,h_t−a), because this number is no larger than h−a and the selected factors have greatest exponents. Let their subgroup be G'. Under multiplication by 4^j, its order log L_j satisfies
 L_j ≥ q_j(h−a) + Σ_{t=q+1}^{34} max(0,h_t−a)
     ≥ Q_j H−M−Q_j(a−s).
Its exponent is at most 2^{Q_j}. Run the same exact primary-group argument: on nil zero-primary G0, |4^j G0|≤4^{J_j}; quotienting by the mixed group's intersection and then multiplying gives D a quotient of a subgroup of residual G'', exponent≤2^{Q_j}. Thus
 L_j≤2J_j+ν₂ f(−4), and L_j≤2J_j+(Q_j/2)α₂
with α₂=ν₂ f(0)≥0. The second inequality follows by w≤(Q_j/2)min(w,2) for each cyclic exponent w≤Q_j, rather than the original uniform q_j cap. Both are exactly the inequalities used in the completed q34 proof with common lower L_j≥Q_j R(1/16−g), g=(a−s)/R, provided R≤16H−M/2. All remaining energy, spectral orbit, characteristic, entropy and trace resources of the q34 checker follow unchanged from these inequalities. The mixed cap does not need any assumption about how the highest exponents map through the generalized −4 quotient.

## 3. Conclusion and scope

Suppose E<16h. Then H>0 and R>0 (otherwise C²=4C and h=s). If R≤16H−M/2, both transfer and group targets of the unrestricted completed q34 certificate hold, and its compact-domain reduction/three closed domains contradict existence. Thus R>16H−M/2. Equivalently positive integer deficit 16h−E<M/2, so 16h−E≤ceil(M/2)−1. If M=0,1,2 no positive deficit is possible. Including E≥16h cases yields (A).

For q33 this improves the earlier H≤2 saturation to any number of high factors, provided at most two are exactly valuation35. It does not classify equality at q33, show generic q33 saturation, or add a new Lean theorem. The arguments are ordinary exact algebra and reuse the existing audited q34 computational certificate.


## 4. Sharper uncapped-transfer and actual primary-deficiency refinement

This strengthens (A) using two independent choices of subgroup, one for volume transfer and another for the norm-aware group proof. Suppose h>a (otherwise Schur already gives saturation). Define
 M_tr=36H−Σ_{finite high ν_i≥q+2} ν_i,
 M_grp=Σ_{t=q+1}^{34} min(h−h_t,h−a),
 M_eff=max(0,M_tr,M_grp).
Both M_tr and M_grp are no greater than M from the previous theorem.

For the transfer use full finite cyclic summands of each valuation ν_i, without the cap36. The kernel remains killed by d^j (on 2-primary groups also for the filtered maps) and contributes order at most 2^{2jH}. Thus image torsion lower is 2^{Q_j H−M_tr}. No exponent cap is needed for this transfer; integrality/denominator estimates only use total order.

For the norm-aware group argument retain the separate cap36 and the exact lower counts after quotienting generalized −4. Rather than dropping the max terms in section 2, keep
 L_j≥q_j(h−a)+Σ_{t=q+1}^{34}max(0,h_t−a)
     =Q_j(h−a)−M_grp.
The identity uses (h−a)−max(0,h_t−a)=min(h−h_t,h−a). The group exponent is still ≤2^{Q_j}, so both group inequalities hold precisely as in section 2.

Both types of necessary input for the completed q34 certificate follow if R≤16H−M_eff/2. Consequently any E<16h has positive integer deficit <M_eff/2, and
 E≥16h−max(0,ceil(M_eff/2)−1).
The stronger saturation criterion is M_eff≤2, with h≤a handled directly.

For q33 write M=#ν_i=35 over finite factors. Then M_grp=min(M,h−a), and M_tr=M−Σ_{ν_i≥37}(ν_i−36). Thus, besides the original M≤2 class, saturation holds if h−a≤2 and enough higher valuation surplus offsets all but at most two units of M. This is useful when high Smith orders vary widely. It is not an unconditional q33 saturation or equality classification.


## 5. Optional strongest 2-primary transfer-only form

In section 4 the transfer subgroup can instead be the entire finite 2-primary torsion of coker C. For each j its kernel killed by 4^j has order at most 2^{Σ_i min(ν_i,2j)}, independent of actual kernel structure. Thus the transfer image log₂ order is at least T_j=Σ_{all finite ν_i} max(ν_i−2j,0). This includes lower Smith exponents above 2j and requires no high-factor cap. Define M_tr,j=Q_j H−T_j (j=1,2), each no greater than M_tr in section 4. Retain M_grp from that section. The sharper sufficient simulation condition is
 R≤16H−Δ_eff,
 Δ_eff=max(0, (16/34)M_tr,1, (16/32)M_tr,2, M_grp/2).
The factor M_grp/2 covers both group requirements because M_grp≥0 and Q₂=32. Thus any positive integer deficit 16h−E is strictly less than Δ_eff, yielding the explicit bound
 E≥16h−max(0,ceil(Δ_eff)−1).
In particular Δ_eff≤1 suffices for saturation. This subsumes the simpler M_eff criterion. All T_j and M_grp are computed from actual integer Smith exponents and the algebraic −4 multiplicity; no numerical optimization is needed. If h≤a, Schur handles the result before these definitions. The entire q34 proof is reused only as a valid necessary-resource certificate.

In particular the more elementary bound M<= (34−q)H yields the dimension-deficient estimate E>=16s+floor((q−2)H/2)+1 for H>0, and F_k>=floor((q−2)k/2)+1 for k>=1 (when E>=16h these inequalities follow directly). The mixed cap can be much sharper, especially when most large finite factors already meet the q34 cutoff. This is not a claim to settle generic q33 or q32.

## 6. Nil-kernel cardinality refinement

Ordinary integer resource, no q33 threshold by itself. Let d=4, integral A, C=dI+A, finite 2-primary subgroup G of coker C (any selected cyclic caps, including full finite summands), j≥1. Set L_j=ker_Q A^j, z_j=dim L_j. Its ambient lattice Λ_j=L_j∩Z^n is primitive, invariant under A and C. On L_j, A is nilpotent, hence C|L_j has determinant d^{z_j}, and CΛ_j⊂Λ_j has index d^{z_j}. The image Γ_j of Λ_j in coker C therefore has finite cardinality at most d^{z_j} (it is a quotient of Λ_j/CΛ_j).

For unfiltered multiplier B=Aᵀ A^j, define homomorphism coker C→coker(Aᵀ C A^j) by [x]↦[Bx]. As already established, if the image is zero then x−Cy∈ker A^j for suitable integral y, because Aᵀ injective on im A. So the kernel on G lies in Γ_j and is killed by d^j (A acts as −d on coker C). Hence
|ker(B|G)|≤min(|G[d^j]|, d^{z_j}).
For filtered B=Aᵀ A^j(A−I), a kernel representative x−Cy lies in ker[A^j(A−I)]. Multiplying by A−I gives integral vector in ker A^j and acts as −(d+1) modulo C, which is an automorphism of finite 2-primary G since d even. Thus filtered kernel injects via this multiplication into Γ_j, and same cardinality bound holds. The usual killed by d^j bound holds since d+1 odd invertible on G.

If G selected H high factors with exponents ν_i≥q+2 (uncapped or capped at36), this gives torsion-image order ≥2^{Σν_i−2 min(jH,z_j)} (all ν_i≥2j for j=1,2 in q≥4). More generally use log₂|G|−min(Σ min(ν_i,2j),2 z_j) with all finite factors. The existing transfer volume and primitive denominator upper bounds remain valid, but the lower can increase when z_j<jH.

In orthogonal K⊕K⊥ splitting, rank A^j=s+rank X^j (top (−d)^j I invertible). Therefore z_j=n−s−r_j=z_A+r1−r_j with z_A=dim ker A. At q33, for H selected exactly exponent35, j1 lower reaches q34 target 34H if z_A≤H/2, and j2 lower reaches 32H if z_A+r1−r2≤3H/2. The separate norm-aware primary group still has the actual q33 lengths, unless mixed Smith surplus handles them. Thus no automatic q34 simulation or full q33 claim from this inequality alone. It is an additional exact structural resource for small nil-kernel/known Smith exponent regimes.

In §5, therefore, the all-finite transfer T_j can be replaced by the stronger Σ finite ν_i − min(Σ min(ν_i,2j),2 z_j); retain M_grp unchanged, and use the same Δ_eff formula. This only changes the valid transfer lower, not the primary exponent cap.
