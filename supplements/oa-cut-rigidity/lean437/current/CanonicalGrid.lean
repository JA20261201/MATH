import CanonicalCover

noncomputable section
open OAGeneralCuts OAGeneralRigidity OA9Third
namespace OACanonicalCover
set_option maxRecDepth 8000
set_option maxHeartbeats 700000
/-- The input consists of ordinary, unscaled project data: Z=dV is integral,
one global integer lift B, and one complex error tensor E. The locations
certified here are the locations of E itself; no residual is presumed. -/
theorem grid_certificate {d Q m : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0)
    (hmd : m ∣ d) (hmQ : m ∣ Q) (Z B : W → ℤ) (E V : Tensor 2 (Fin 3))
    (grid : ∀ w, (Z w : ℂ) = (d:ℂ) * V w)
    (model : ∀ w, V w = indicator TC w + (Q:ℂ) * (B w:ℂ) + E w)
    (cp : CPAtMost V 6) (budget : (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) < 4) :
    ∃ a b c : Fin 81, a < b ∧ b < c ∧
      (∀ w, E w ≠ 0 ↔ w = decode a ∨ w = decode b ∨ w = decode c) ∧
      allSix a b c ∧ ∃ t, certSpec a b c t = true := by
  let U : W → ℤ := fun w => if TC w then 1 else 0
  have u (w : W) : (U w : ℂ) = indicator TC w := by
    by_cases h : TC w <;> simp [U, indicator, h]
  let R : W → ℤ := fun w => Z w - d * U w - d * Q * B w
  have hr : ∀ w, (R w : ℂ) = (d:ℂ)*E w :=
    OAEnergy.residual_integral d Q Z U B V E grid (by intro w; rw [u]; exact model w)
  have hl := OAEnergyThree.energy_lt_four_of_budget R E d hr budget
  have hm' (w : W) : (d:ℂ)*V w = (d:ℂ)*indicator TC w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ) := by
    rw [model,hr]
    push_cast
    ring
  obtain ⟨a,b,c,ab,bc,hs,rest⟩ := exists_certificate hm hd hmd hmQ B R V hm' cp (by omega)
  refine ⟨a,b,c,ab,bc,?_,rest⟩
  intro w
  rw [← hs w]
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd
  have h : (R w : ℂ) = 0 ↔ E w = 0 := by rw [hr]; simp [hd']
  exact not_congr (h.symm.trans Int.cast_eq_zero)

#print axioms grid_certificate

end OACanonicalCover
