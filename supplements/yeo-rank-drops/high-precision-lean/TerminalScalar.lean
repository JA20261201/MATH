import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace TerminalScalar
/-- Finite-parameter norm threshold used in the terminal-coordinate pruning at d=4.
This does not prove the matrix norm estimate. -/
theorem even_rank_one_threshold (r R : ℕ) (hr : 1 ≤ r) (hr17 : r ≤ 17)
    (hR : R < r) : 2*R^r < r^r := by
  have hle : R ≤ r-1 := by omega
  have hpow : R^r ≤ (r-1)^r := Nat.pow_le_pow_left hle r
  have hsharp : 2*(r-1)^r < r^r := by
    interval_cases r <;> decide
  omega
/-- The endpoint deletion preserves the arithmetic deficit. -/
theorem deficit_preserved (J v q : ℕ) (hJ : 1 ≤ J) (hq : 2*J+v=q+1) :
    2*(J-1)+v+1=q := by omega
#print axioms even_rank_one_threshold
#print axioms deficit_preserved
end TerminalScalar
