import TernaryEnergy
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Ring.Abs

/- No assumed Hadamard inequality. Sparse integer determinant bound from actual
   Mathlib determinant, row expansion, and the three-by-three energy core. -/
namespace TernaryCut
open Finset BigOperators Matrix

theorem det_nonzero_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : A.det ≠ 0) : ∀ i, ∃ j, A i j ≠ 0 := by
  intro i
  by_contra! hz
  exact h (Matrix.det_eq_zero_of_row_eq_zero i hz)

/-- Expansion at a unit row deletes one row and one column without changing
    absolute determinant. -/
theorem det_abs_remove {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (i j : Fin (n+1)) (hv : A i j = 1 ∨ A i j = -1)
    (hz : ∀ k, k ≠ j → A i k = 0) :
    |A.det| = |(A.submatrix i.succAbove j.succAbove).det| := by
  have he : A.det = (-1 : ℤ)^((i : ℕ)+(j : ℕ)) * A i j *
      (A.submatrix i.succAbove j.succAbove).det := by
    rw [Matrix.det_succ_row A i]
    apply sum_eq_single j
    · intro k _ hk
      simp [hz k hk]
    · simp
  rw [he,abs_mul,abs_mul,abs_pow]
  have hab : |A i j|=1 := by rcases hv with hh|hh <;> norm_num [hh]
  norm_num [hab]

theorem small_det_one (A : Matrix (Fin 1) (Fin 1) ℤ)
    (he : energy A ≤ 4) : |A.det| ≤ 2 := by
  rw [Matrix.det_fin_one, abs_le]
  have h : (A 0 0)^2 ≤ 4 := by simpa [energy,rowEnergy] using he
  constructor
  · by_contra! hh
    have : A 0 0 ≤ -3 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -A 0 0-3 by omega) (show 0 ≤ -A 0 0+3 by omega)]
  · by_contra! hh
    have : 3 ≤ A 0 0 := by omega
    nlinarith [mul_nonneg (show 0 ≤ A 0 0-3 by omega) (show 0 ≤ A 0 0+3 by omega)]

theorem small_det_two (A : Matrix (Fin 2) (Fin 2) ℤ)
    (he : energy A ≤ 5) : |A.det| ≤ 2 := by
  rw [Matrix.det_fin_two,abs_le]
  have h : (A 0 0)^2+(A 0 1)^2+(A 1 0)^2+(A 1 1)^2 ≤ 5 := by
    simpa [energy,rowEnergy,Fin.sum_univ_succ,add_assoc] using he
  constructor
  · by_contra! hh
    have hprod : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≤ -3 := by omega
    nlinarith [sq_nonneg (A 0 0 + A 1 1), sq_nonneg (A 0 1 - A 1 0)]
  · by_contra! hh
    have hprod : 3 ≤ A 0 0 * A 1 1 - A 0 1 * A 1 0 := by omega
    nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]

theorem small_det_three (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : energy A ≤ 6) : |A.det| ≤ 2 := by
  by_cases hz : A.det = 0
  · simp [hz]
  have hr := det_nonzero_rows A hz
  by_cases hunit : ∃ i, rowEnergy (A i) ≤ 1
  · obtain ⟨i,hi⟩ := hunit
    obtain ⟨j,hv,hz'⟩ := unit_row (A i) hi (hr i)
    rw [det_abs_remove A i j hv hz']
    apply small_det_two
    have hh := remove_energy A i j (hr i)
    change energy (A.submatrix i.succAbove j.succAbove) + 1 ≤ energy A at hh
    omega
  · push Not at hunit
    have hh : ∀ i : Fin 3, rowEnergy (A i) ≤ 2 := by
      intro i
      unfold energy at h
      rw [Fin.sum_univ_succAbove _ i] at h
      have hother : (4:ℤ) ≤ ∑ k : Fin 2, rowEnergy (A (i.succAbove k)) := by
        calc
          4 = ∑ _ : Fin 2, (2:ℤ) := by simp
          _ ≤ _ := sum_le_sum (fun k _ => by have := hunit (i.succAbove k); omega)
      omega
    rw [Matrix.det_fin_three]
    exact detExpr3_small A hh

theorem small_det_four (A : Matrix (Fin 4) (Fin 4) ℤ)
    (he : energy A ≤ 7) : |A.det| ≤ 2 := by
  by_cases hz : A.det = 0
  · simp [hz]
  have hr := det_nonzero_rows A hz
  obtain ⟨i,j,hv,hz'⟩ := small_energy_has_unit_row A (by norm_num) (by norm_num; exact he) hr
  rw [det_abs_remove A i j hv hz']
  apply small_det_three
  have hh := remove_energy A i j (hr i)
  change energy (A.submatrix i.succAbove j.succAbove) + 1 ≤ energy A at hh
  omega

theorem small_det_five (A : Matrix (Fin 5) (Fin 5) ℤ)
    (he : energy A ≤ 8) : |A.det| ≤ 2 := by
  by_cases hz : A.det = 0
  · simp [hz]
  have hr := det_nonzero_rows A hz
  obtain ⟨i,j,hv,hz'⟩ := small_energy_has_unit_row A (by norm_num) (by norm_num; exact he) hr
  rw [det_abs_remove A i j hv hz']
  apply small_det_four
  have hh := remove_energy A i j (hr i)
  change energy (A.submatrix i.succAbove j.succAbove) + 1 ≤ energy A at hh
  omega

/-- A nonzero five-minor whose determinant is divisible by three necessarily
    costs at least nine integer squared residual units. -/
theorem det_five_div_three_energy (A : Matrix (Fin 5) (Fin 5) ℤ)
    (h : A.det ≠ 0) (hd : (3:ℤ) ∣ A.det) : 9 ≤ energy A := by
  by_contra! hh
  have hb := small_det_five A (by omega)
  exact h (Int.eq_zero_of_abs_lt_dvd hd (by omega))

#print axioms det_abs_remove
#print axioms small_det_three
#print axioms small_det_five
#print axioms det_five_div_three_energy
end TernaryCut
