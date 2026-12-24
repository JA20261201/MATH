import Mathlib.Tactic.NormNum
namespace HighPrecisionFiniteFilter

/-- Conditional integer filter; the determinant, graph, and Gram arguments
in the paper must supply these inequalities. No matrix enumeration is used. -/
theorem singular_one_filter (q e p w W z : ℕ)
    (hq : (q = 27 ∧ e ≤ 41) ∨ (q = 28 ∧ e ≤ 41) ∨
          (q = 30 ∧ e ≤ 44) ∨ (q = 33 ∧ e ≤ 47) ∨ (q = 34 ∧ e ≤ 47))
    (hp : 5 ≤ p) (hew : w ≤ e) (hW : W ≤ w)
    (hpw : p ≤ w+1) (hpW : W+1 ≤ p+z)
    (h1 : 6*(q+2)+6*p+4 < 6*e+p)
    (h2 : 6*q+6*w+4 < 6*e+p)
    (hGram : (W=14 ∧ z≤1) ∨ (W=15 ∧ z≤3) ∨
             (W=16 ∧ z≤5) ∨ (W=17 ∧ z≤9)) :
    (q=27 ∨ q=30 ∨ q=33) ∧ e=q+14 ∧ p=13 ∧ w=15 ∧ W=15 ∧ z=3 := by
  omega

#print axioms singular_one_filter
end HighPrecisionFiniteFilter
