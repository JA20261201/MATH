import OAMatchedFourBridge

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity OACanonicalCover
namespace OAMatchedFourBridge

/-- The grid precision and correction modulus are independent here. -/
def MixedCosts (d q : ℕ) : Set ℝ :=
  { c | ∃ (Z B : W → ℤ) (V E : Tensor 2 (Fin 3)),
      (∀ w, (Z w:ℂ) = (d:ℂ)*V w) ∧
      (∀ w, V w = indicator TC w + (q:ℂ)*(B w:ℂ) + E w) ∧
      CPAtMost V 6 ∧ c = (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) }

/-- Dividing the correction modulus preserves the very same approximant,
    error and energy: only the shared integer lift changes. -/
theorem transfer_cost_of_dvd {d q q' : ℕ} (h : q ∣ q') :
    MixedCosts d q' ⊆ MixedCosts d q := by
  obtain ⟨k, rfl⟩ := h
  intro c hc
  obtain ⟨Z, B, V, E, grid, model, cp, he⟩ := hc
  refine ⟨Z, (fun w => (k:ℤ)*B w), V, E, grid, ?_, cp, he⟩
  intro w
  rw [model w]
  push_cast
  ring

theorem dividing_cost_four_attained {d q : ℕ} (hd : 2 ≤ d) (hdvd : q ∣ d) :
    (4 : ℝ) ∈ MixedCosts d q :=
  transfer_cost_of_dvd hdvd (show (4:ℝ) ∈ MixedCosts d d from (exact_matched_cost d hd).1)

/-- In the divisible-modulus family four is not merely attained: the
    established valuation obstruction also rules out every smaller cost. -/
theorem dividing_precision_exact_four (p d q : ℕ) [Fact p.Prime]
    (hd : 2 ≤ d) (hq : 2 ≤ q) (hdvd : q ∣ d)
    (hv : 0 < multiplicity p d) (hg : multiplicity p d < 2 * multiplicity p q) :
    IsLeast (MixedCosts d q) 4 := by
  refine ⟨dividing_cost_four_attained hd hdvd, ?_⟩
  intro c hc
  obtain ⟨Z, B, V, E, grid, model, cp, he⟩ := hc
  rw [he]
  exact OACanonicalThirdObstruction.valuation_third_cost p d q (by omega) hq hv hg
    Z B V E grid model cp

#print axioms transfer_cost_of_dvd
#print axioms dividing_cost_four_attained
#print axioms dividing_precision_exact_four
end OAMatchedFourBridge
