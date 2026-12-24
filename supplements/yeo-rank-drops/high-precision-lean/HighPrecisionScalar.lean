import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
Scalar interpolation only. The inequalities supplied as hypotheses have
to be justified independently by matrix/rank/valuation arguments.
-/
namespace HighPrecisionScalar

theorem interpolation_impossible
    (s t G p w α δ : ℝ)
    (hs : 0 < s)
    (hw : G * s < w)
    (hp : G * s / 2 ≤ p)
    (ha : α < 1)
    (hd : 0 < δ)
    (hfirst : (1 - α) * p < (t - 1) * s)
    (hsecond : (1 - δ - α) * p + δ * w ≤ (t - 1 + δ) * s - δ)
    (hcases : (δ ≤ 1 - α ∧ t - 1 + δ ≤ (1 + δ - α) * G / 2)
           ∨ (1 - α ≤ δ ∧ t - 1 ≤ (1 - α) * (G - 1))) : False := by
  have hw' := mul_lt_mul_of_pos_left hw hd
  rcases hcases with ⟨hδ, hG⟩ | ⟨hδ, hG⟩
  · have hcoeff : 0 ≤ 1 - δ - α := by linarith
    have hp' := mul_le_mul_of_nonneg_left hp hcoeff
    have hG' := mul_le_mul_of_nonneg_right hG hs.le
    linarith only [hp', hw', hG', hsecond, hd]
  · have hu : 0 < 1 - α := by linarith
    have hG' := mul_le_mul_of_nonneg_right hG hs.le
    have hp' : p < (G - 1) * s := by
      by_contra! hn
      have hn' := mul_le_mul_of_nonneg_left hn hu.le
      linarith only [hfirst, hG', hn']
    have hcoeff : 0 ≤ δ + α - 1 := by linarith
    have hp'' := mul_le_mul_of_nonneg_left hp'.le hcoeff
    linarith only [hp'', hw', hG', hsecond, hd]

#print axioms interpolation_impossible

end HighPrecisionScalar
