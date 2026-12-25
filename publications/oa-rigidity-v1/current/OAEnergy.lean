import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
open scoped BigOperators
namespace OAEnergy
variable {β : Type*} [Fintype β]
def energy (R : β → ℤ) : ℕ := ∑ w, (R w).natAbs^2
theorem small_support (R : β → ℤ) (h : energy R < 3) :
    (Finset.univ.filter (fun v => R v ≠ 0)).card ≤ 2 := by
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
  change S.card ≤ 2
  omega

theorem signed (R : β → ℤ) (h : energy R < 3) (v : β) (hv : R v ≠ 0) :
    R v = 1 ∨ R v = -1 := by
  have hl : (R v).natAbs^2 ≤ energy R :=
    Finset.single_le_sum (fun i _ => Nat.zero_le ((R i).natAbs^2)) (Finset.mem_univ v)
  have hu : (R v).natAbs < 2 := by
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    omega
  omega

/-- Real squared Frobenius budget. For a complex family E its squared
Frobenius norm is exactly the sum of its entrywise squared norms, normSq. -/
theorem energy_eq_scaled (R : β → ℤ) (E : β → ℂ) (d : ℤ)
    (scale : ∀ v, (R v : ℂ) = (d : ℂ) * E v) :
    (energy R : ℝ) = (d:ℝ)^2 * ∑ v, Complex.normSq (E v) := by
  rw [Finset.mul_sum]
  simp only [energy,Nat.cast_sum,Nat.cast_pow]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg Complex.normSq (scale i)
  rw [Complex.normSq_mul, Complex.normSq_intCast, Complex.normSq_intCast] at he
  calc
    ((R i).natAbs:ℝ)^2 = (R i : ℝ)*(R i : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, pow_two]
    _ = _ := by simpa [pow_two] using he

theorem energy_lt_three_of_budget (R : β → ℤ) (E : β → ℂ) (d : ℤ)
    (scale : ∀ v, (R v : ℂ) = (d : ℂ)*E v)
    (budget : (d:ℝ)^2 * (∑ v, Complex.normSq (E v)) < 3) : energy R < 3 := by
  rw [← energy_eq_scaled R E d scale] at budget
  exact_mod_cast budget

omit [Fintype β] in
/-- If the grid representative dA is integer, so is the scaled residual dE. -/
theorem residual_integral (d Q : ℤ) (Z T B : β → ℤ) (A E : β → ℂ)
    (grid : ∀ v, (Z v:ℂ) = (d:ℂ) * A v)
    (model : ∀ v, A v = (T v:ℂ) + (Q:ℂ)*(B v:ℂ) + E v) :
    ∀ v, ((Z v - d*T v - d*Q*B v : ℤ) : ℂ) = (d:ℂ)*E v := by
  intro v
  push_cast
  rw [grid v, model v]
  ring

#print axioms small_support
#print axioms signed
#print axioms energy_lt_three_of_budget
#print axioms residual_integral
end OAEnergy
