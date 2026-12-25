import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace Yeo.KernelLayerCurvature

/-- The AM-GM layer-volume estimate implies the additive trace deficit bound.
    The geometric AM-GM premise is supplied explicitly. -/
theorem energy_of_layer_volume (l e v : ℝ) (hl : 0 < l)
    (he : l * Real.exp (2 * v / l) ≤ e) : l - e ≤ -2 * v := by
  have ht : 2 * v / l + 1 ≤ Real.exp (2 * v / l) := by
    simpa [add_comm] using (Real.add_one_le_exp (2 * v / l))
  have hm := mul_le_mul_of_nonneg_left ht (le_of_lt hl)
  have hx : l * (2 * v / l + 1) = l + 2 * v := by
    field_simp [ne_of_gt hl]
    ring
  rw [hx] at hm
  linarith only [he, hm]

/-- Finite second-difference telescoping. Index j corresponds to layer H_(j+1).
    The penalty can have either sign and may include negative log saturation
    indices. No monotonicity of d or p is needed. -/
theorem sum_curvature_deficit (r e d p : ℕ → ℝ) (m : ℕ)
    (h : ∀ j < m, r j - e j ≤
        2 * (d (j + 2) - 2 * d (j + 1) + d j + p j)) :
    (∑ j ∈ Finset.range m, (r j - e j)) ≤
      2 * (d (m + 1) - d m - d 1 + d 0 +
        ∑ j ∈ Finset.range m, p j) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hs := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n)))
    have hn := h n (Nat.lt_succ_self n)
    simp only [Finset.sum_range_succ]
    have hi : n + 1 + 1 = n + 2 := by omega
    simp only [hi] at *
    linarith only [hs, hn]

/-- Logarithmic layer-curvature bound directly from finite volume premises.
    d j is log covolume of S_j, and p j is log of the saturated quotient
    penalty (optionally minus log of the integer image index). -/
theorem sum_curvature_from_volumes (r e d p : ℕ → ℝ) (m : ℕ)
    (hr : ∀ j < m, 0 < r j)
    (he : ∀ j < m,
      r j * Real.exp
        (2 * (2 * d (j + 1) - d (j + 2) - d j - p j) / r j) ≤ e j) :
    (∑ j ∈ Finset.range m, (r j - e j)) ≤
      2 * (d (m + 1) - d m - d 1 + d 0 +
        ∑ j ∈ Finset.range m, p j) := by
  apply sum_curvature_deficit
  intro j hj
  have h := energy_of_layer_volume (r j) (e j)
    (2 * d (j + 1) - d (j + 2) - d j - p j) (hr j hj) (he j hj)
  linarith only [h]

/-- q=32 numerical implication of the established d=4 group inequality.
    The original lattice/Schur arguments are explicit hypotheses; the
    theorem verifies their algebraic composition and coefficient constants. -/
theorem q32_curvature_saturation (E a h x J E0 B : ℝ)
    (henergy : 16 * a ≤ E)
    (hx : 0 ≤ x)
    (hrow : x + E0 ≤ E - 16 * a)
    (hbridge : J - E0 ≤ 2 * B)
    (hcurv : B ≤ 0)
    (hgroup : a < h → (32 + 4 * (33 / 25 : ℝ)) * (h - a) ≤
      (17 / 8 : ℝ) * x + (2 + 8 * (33 / 25 : ℝ) / 32) * J) :
    16 * h ≤ E := by
  by_cases hah : h ≤ a
  · linarith only [henergy, hah]
  · have hg := hgroup (lt_of_not_ge hah)
    linarith only [hg, hx, hrow, hbridge, hcurv]

/-- q=33 allows curvature up to the remaining energy divided by 64. -/
theorem q33_curvature_saturation (E a h x J E0 B : ℝ)
    (henergy : 16 * a ≤ E)
    (hx : 0 ≤ x)
    (hrow : x + E0 ≤ E - 16 * a)
    (hbridge : J - E0 ≤ 2 * B)
    (hcurv : B ≤ (E - 16 * a) / 64)
    (hgroup : a < h → (33 + 4 * (33 / 25 : ℝ)) * (h - a) ≤
      (17 / 8 : ℝ) * x + (2 + 8 * (33 / 25 : ℝ) / 33) * J) :
    16 * h ≤ E := by
  by_cases hah : h ≤ a
  · linarith only [henergy, hah]
  · have hg := hgroup (lt_of_not_ge hah)
    linarith only [hg, hx, hrow, hbridge, hcurv]

#print axioms energy_of_layer_volume
#print axioms sum_curvature_deficit
#print axioms sum_curvature_from_volumes
#print axioms q32_curvature_saturation
#print axioms q33_curvature_saturation

end Yeo.KernelLayerCurvature
