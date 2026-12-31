import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Cycle17.HeightScalar

noncomputable def B (d : ℝ) := Real.log (d+1) - 1/(2*(d+1))

theorem B_nonneg {d : ℝ} (hd : 2 ≤ d) : 0 ≤ B d := by
  have hd1 : 0 < d+1 := by linarith
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hd1)
  rw [one_div, Real.log_inv] at h
  have hdiv : 1/(d+1) ≤ (1:ℝ)/3 :=
    (div_le_div_iff_of_pos_left (by norm_num) hd1 (by norm_num)).2 (by linarith)
  unfold B
  have heq : 1/(2*(d+1)) = (1/(d+1))/2 := by field_simp
  rw [heq]
  simp only [one_div] at hdiv ⊢
  linarith

theorem height_scalar {d x : ℝ} (hd : 2 ≤ d) (hx : 0 < x) :
    Real.log (d+Real.sqrt x) ≤ x*Real.log (d+1)- B d * Real.log x := by
  have hd1 : 0 < d+1 := by linarith
  have hn : 0 < d + Real.sqrt x := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hn hd1)
  rw [Real.log_div hn.ne' hd1.ne'] at ht
  have hs := Real.sq_sqrt hx.le
  have hsq := sq_nonneg (Real.sqrt x-1)
  have hfrac : (d+Real.sqrt x)/(d+1)-1 ≤ (x-1)/(2*(d+1)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(d+1))).mpr
    field_simp
    nlinarith
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) (B_nonneg hd)
  unfold B at hlog ⊢
  have hz : Real.log (d+1) + (x-1)/(2*(d+1)) =
      x*Real.log (d+1) - (Real.log (d+1) - 1/(2*(d+1)))*(x-1) := by ring
  linarith

theorem shift_two_height_penalty : B 2 < 1 := by
  have h : (3 : ℝ) < (13/12)^14 := by norm_num
  have hl := Real.log_lt_log (by norm_num : (0:ℝ)<3) h
  rw [Real.log_pow] at hl
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13/12)
  unfold B
  norm_num at hl ht ⊢
  linarith

#print axioms B_nonneg
#print axioms height_scalar
#print axioms shift_two_height_penalty
end Cycle17.HeightScalar
