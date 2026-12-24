import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace YeoStackedVolume
open Real

/-- A universal scalar estimate for the volume of a stacked matrix.
The coefficient of y is e/2, with e = exp 1. -/
theorem log_sqrt_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hpos : 0 < x^2+y) :
    log (sqrt (x^2+y)) ≤ x - 1 + (exp 1 / 2)*y := by
  rw [log_sqrt hpos.le]
  have he : 0 < exp 1 := exp_pos _
  have he4 : exp 1 ≤ 4 := (exp_one_lt_three).le.trans (by norm_num)
  by_cases h : exp 1 * x ≤ 2
  · have ht := log_le_sub_one_of_pos (mul_pos he hpos)
    rw [log_mul he.ne' hpos.ne', log_exp] at ht
    have hh := mul_le_mul_of_nonneg_right h hx
    nlinarith
  · have hgt : 2 < exp 1 * x := lt_of_not_ge h
    have hhalf : (1 : ℝ)/2 ≤ x := by
      have hh := mul_le_mul_of_nonneg_right he4 hx
      linarith
    have hx' : 0 < x := by linarith
    have hx2 : 0 < x^2 := by positivity
    have hprod : 1 ≤ exp 1 * x^2 := by
      have hh := mul_le_mul_of_nonneg_right hgt.le hx
      nlinarith
    have hdiv : y / x^2 ≤ exp 1 * y := by
      apply (div_le_iff₀ hx2).2
      have hh := mul_le_mul_of_nonneg_right hprod hy
      nlinarith
    have ht := log_le_sub_one_of_pos (div_pos hpos hx2)
    rw [log_div hpos.ne' hx2.ne', log_pow] at ht
    have hratio : (x^2+y)/x^2 - 1 = y/x^2 := by
      rw [add_div, div_self hx2.ne']
      ring
    rw [hratio] at ht
    have hxlog := log_le_sub_one_of_pos hx'
    linarith

#print axioms log_sqrt_le
end YeoStackedVolume
