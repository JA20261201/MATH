import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace Q31Arithmetic
/-- Exact arithmetic comparisons in the closing written proof.
The matrix and Perron assumptions are not Lean-verified by this file. -/
theorem det_ratio_cert : (575:ℕ)^31 < 144*496^31 := by decide
theorem unit_orbit_cert : (21:ℕ)^11 < 32*16^11 := by decide
theorem gram_reference_cert (m : ℕ) (hm : 2 ≤ m) (hm14 : m ≤ 14) :
    20^m*11^(30-m) < m^m*(30-m)^(30-m) := by
  interval_cases m <;> decide
theorem trace_reference_cert (m : ℕ) (hm : 2 ≤ m) (hm14 : m ≤ 14) :
    (16*m+44)^m < 16*(16*m)^m := by
  interval_cases m <;> decide
#print axioms det_ratio_cert
#print axioms unit_orbit_cert
#print axioms gram_reference_cert
#print axioms trace_reference_cert
end Q31Arithmetic
