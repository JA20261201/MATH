import OAEnergy
noncomputable section
open scoped BigOperators
namespace OAEnergyThree
variable {β : Type*} [Fintype β]
open OAEnergy
theorem small_support (R : β → ℤ) (h : energy R < 4) :
    (Finset.univ.filter (fun v => R v ≠ 0)).card ≤ 3 := by
  classical
  let S := Finset.univ.filter (fun v => R v ≠ 0)
  have hf (w : β) (hw : w ∈ S) : 1 ≤ (R w).natAbs ^ 2 := by
    have hne : R w ≠ 0 := (Finset.mem_filter.mp hw).2
    have := Int.natAbs_pos.mpr hne
    exact Nat.one_le_pow _ _ this
  have h' : S.card ≤ energy R :=
    calc
      S.card = ∑ _w ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ w ∈ S, (R w).natAbs^2 := Finset.sum_le_sum hf
      _ ≤ energy R := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                         (fun _ _ _ => Nat.zero_le _)
  change S.card ≤ 3
  omega

theorem signed (R : β → ℤ) (h : energy R < 4) (v : β) (hv : R v ≠ 0) :
    R v = 1 ∨ R v = -1 := by
  have hl : (R v).natAbs^2 ≤ energy R :=
    Finset.single_le_sum (fun i _ => Nat.zero_le ((R i).natAbs^2)) (Finset.mem_univ v)
  have hu : (R v).natAbs < 2 := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  omega

theorem energy_lt_four_of_budget (R : β → ℤ) (E : β → ℂ) (d : ℤ)
    (scale : ∀ v, (R v : ℂ) = (d : ℂ)*E v)
    (budget : (d:ℝ)^2 * (∑ v, Complex.normSq (E v)) < 4) : energy R < 4 := by
  rw [← energy_eq_scaled R E d scale] at budget
  exact_mod_cast budget


#print axioms small_support
#print axioms signed
#print axioms energy_lt_four_of_budget
end OAEnergyThree
