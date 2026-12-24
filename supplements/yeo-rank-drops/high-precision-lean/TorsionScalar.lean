import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Conditional scalar estimate used in the torsion bound.
No matrix, Smith-normal-form or singular-value arguments are formalized here. -/
namespace TorsionScalar

theorem log_bound (d z j : ℝ)
    (hd : 2 ≤ d) (hz : 0 < z) (hj : 1 ≤ j) :
    let c := 1 / (2 * (d + 1))
    let a := Real.log (d + 1) - c
    let β := c + (j/2) * Real.exp (2*a/j - 1)
    Real.log (d+z) + j * Real.log z ≤ β * z^2 := by
  intro c a β
  have hd1 : 0 < d+1 := by linarith
  have hdz : 0 < d+z := by linarith
  have hj0 : 0 < j := by linarith
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos one_pos (mul_pos (by norm_num) hd1)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hdz hd1)
  rw [Real.log_div hdz.ne' hd1.ne'] at hlog
  have heq : (d+z)/(d+1)-1 = 2*c*(z-1) := by
    dsimp [c]
    field_simp [hd1.ne']
    ring
  rw [heq] at hlog
  have hsq := mul_nonneg hc.le (sq_nonneg (z-1))
  have h1 : Real.log (d+z) ≤ c*z^2+a := by
    dsimp only [a]
    linarith only [hlog, hsq]
  let v := z^2 * Real.exp (2*a/j-1)
  have hv : 0 < v := mul_pos (pow_pos hz _) (Real.exp_pos _)
  have hlogv := Real.log_le_sub_one_of_pos hv
  have hlogveq : Real.log v = 2*Real.log z + 2*a/j-1 := by
    dsimp only [v]
    rw [Real.log_mul (pow_ne_zero _ hz.ne') (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [hlogveq] at hlogv
  have hlogv' := mul_le_mul_of_nonneg_left hlogv (by linarith : 0 ≤ j/2)
  have hjcancel : j/2 * (2*a/j) = a := by
    field_simp [hj0.ne']
  have h2 : j*Real.log z+a ≤ (j/2)*v := by
    calc
      j*Real.log z+a = (j/2)*(2*Real.log z + 2*a/j - 1) + j/2 := by
        linarith only [hjcancel]
      _ ≤ (j/2)*v := by linarith only [hlogv']
  dsimp only [β, v] at *
  linarith only [h1, h2]

#print axioms log_bound

end TorsionScalar
