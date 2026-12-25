import Lean

/- Conditional integer arithmetic for the same-precision reduction.
The projection/support inequalities, graph classification, strip and gluing
lemmas are written proof inputs, not formalized here. -/
namespace YeoCycle73Core

theorem boundary_budget (n D B U : Int)
    (hn : 4*n ≤ 4*D + 7*B) (hb : B ≤ 3*D + U) :
    4*n ≤ 25*D + 7*U := by omega

theorem core_dimension (n D R U : Int)
    (hu : 0 ≤ U) (hs : 125*D+1500*U < 3548*R)
    (hn : 4*n ≤ 25*D+7*U) : 5*n < 887*R := by omega

theorem rank_payment (e e' g g' h h' : Int)
    (he : e' ≤ e-16) (hg : g-1 ≤ g') (hh : h-1 ≤ h') :
    e'-16*g' ≤ e-16*g ∧ 16*h-e ≤ 16*h'-e' := by omega

theorem host_payment (e e' g g' h h' k : Int)
    (he : e' ≤ e-16*k) (hg : g-k ≤ g') (hh : h-k ≤ h') :
    e'-16*g' ≤ e-16*g ∧ 16*h-e ≤ 16*h'-e' := by omega

theorem strip_profile (h h' Hm Hm' Hprev Hprev' u v d : Int)
    (h1 : h=Hm-Hprev) (h2 : h'=Hm'-Hprev')
    (h3 : Hm-Hm'=u) (h4 : Hprev-Hprev'=v) (h5 : u-v=d) :
    h-h'=d := by omega

theorem capped_payment (L L' e e' q qLoss : Int)
    (hL : L-L' ≤ qLoss) (hpaid : 16*qLoss ≤ q*e-q*e') :
    16*L-q*e ≤ 16*L'-q*e' := by omega

end YeoCycle73Core

#print axioms YeoCycle73Core.boundary_budget
#print axioms YeoCycle73Core.core_dimension
#print axioms YeoCycle73Core.rank_payment
#print axioms YeoCycle73Core.host_payment
#print axioms YeoCycle73Core.strip_profile
#print axioms YeoCycle73Core.capped_payment
