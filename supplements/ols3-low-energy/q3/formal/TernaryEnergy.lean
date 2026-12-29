import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/- Integral row-energy facts. No determinant or rank inequality is assumed. -/
namespace TernaryCut
open Finset BigOperators
def rowEnergy {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ j, (v j)^2

def energy {m n : ℕ} (A : Fin m → Fin n → ℤ) : ℤ :=
  ∑ i, rowEnergy (A i)

theorem rowEnergy_nonneg {n : ℕ} (v : Fin n → ℤ) :
    0 ≤ rowEnergy v := sum_nonneg (fun _ _ => sq_nonneg _)

theorem entry_le_rowEnergy {n : ℕ} (v : Fin n → ℤ) (j : Fin n) :
    (v j)^2 ≤ rowEnergy v := by
  exact single_le_sum (f := fun k => (v k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)

theorem energy_nonneg {m n : ℕ} (A : Fin m → Fin n → ℤ) :
    0 ≤ energy A := sum_nonneg (fun _ _ => rowEnergy_nonneg _)

theorem rowEnergy_pos {n : ℕ} (v : Fin n → ℤ) (h : ∃ j, v j ≠ 0) :
    1 ≤ rowEnergy v := by
  obtain ⟨j,hj⟩ := h
  have hv : 1 ≤ (v j)^2 := by
    rcases lt_or_gt_of_ne hj with hh | hh
    · have : v j ≤ -1 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -v j-1 by omega) (show 0 ≤ -v j+1 by omega)]
    · have : 1 ≤ v j := by omega
      nlinarith [mul_nonneg (show 0 ≤ v j-1 by omega) (show 0 ≤ v j+1 by omega)]
  exact hv.trans (entry_le_rowEnergy v j)

theorem rowEnergy_zero_of_entries_zero {n : ℕ} (v : Fin n → ℤ)
    (h : ∀ j, v j = 0) : rowEnergy v = 0 := by
  simp [rowEnergy,h]

theorem unit_row {n : ℕ} (v : Fin n → ℤ) (h : rowEnergy v ≤ 1)
    (hne : ∃ j, v j ≠ 0) :
    ∃ j, (v j = 1 ∨ v j = -1) ∧ (∀ k, k ≠ j → v k = 0) := by
  obtain ⟨j,hj⟩ := hne
  have hs := (entry_le_rowEnergy v j).trans h
  have hsign : v j = 1 ∨ v j = -1 := by
    by_contra! hc
    rcases lt_or_gt_of_ne hj with hh | hh
    · have hb : v j ≤ -2 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -v j-2 by omega) (show 0 ≤ -v j+2 by omega)]
    · have hb : 2 ≤ v j := by omega
      nlinarith [mul_nonneg (show 0 ≤ v j-2 by omega) (show 0 ≤ v j+2 by omega)]
  refine ⟨j,hsign,?_⟩
  intro k hk
  have hsq : (v j)^2=1 := by rcases hsign with hh|hh <;> norm_num [hh]
  have ht : (v k)^2 ≤ ∑ a ∈ univ.erase j, (v a)^2 := by
    exact single_le_sum (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hk,mem_univ _⟩)
  have he := sum_erase_add univ (fun a => (v a)^2) (mem_univ j)
  change _ ≤ 1 at h
  unfold rowEnergy at h
  nlinarith [sq_nonneg (v k)]

theorem small_energy_has_unit_row {n : ℕ} (A : Fin n → Fin n → ℤ)
    (hn : 4 ≤ n) (hE : energy A ≤ (n : ℤ)+3)
    (hrows : ∀ i, ∃ j, A i j ≠ 0) :
    ∃ i j, (A i j = 1 ∨ A i j = -1) ∧ ∀ k, k ≠ j → A i k = 0 := by
  by_contra! hall
  have htwo : ∀ i, 2 ≤ rowEnergy (A i) := by
    intro i
    by_contra! hi
    obtain ⟨j,hj,hzero⟩ := unit_row (A i) (by omega) (hrows i)
    obtain ⟨k,hk,hkz⟩ := hall i j hj
    exact hkz (hzero k hk)
  have htot : (n : ℤ)*2 ≤ energy A := by
    calc
      (n : ℤ)*2 = ∑ _ : Fin n, (2:ℤ) := by simp
      _ ≤ energy A := sum_le_sum (fun i _ => htwo i)
  omega

theorem remove_energy {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℤ)
    (i j : Fin (n+1)) (hi : ∃ k, A i k ≠ 0) :
    energy (fun a b => A (i.succAbove a) (j.succAbove b)) + 1 ≤ energy A := by
  have hr := rowEnergy_pos (A i) hi
  unfold energy
  rw [Fin.sum_univ_succAbove _ i]
  have hle : (∑ a : Fin n, rowEnergy (fun b => A (i.succAbove a) (j.succAbove b))) ≤
      ∑ a : Fin n, rowEnergy (A (i.succAbove a)) := by
    apply sum_le_sum
    intro a _
    unfold rowEnergy
    rw [Fin.sum_univ_succAbove _ j]
    nlinarith [sq_nonneg (A (i.succAbove a) j)]
  change (∑ a : Fin n, rowEnergy (fun b => A (i.succAbove a) (j.succAbove b))) + 1 ≤ _
  omega

theorem energy_subset {m n p q : ℕ} (A : Fin m → Fin n → ℤ)
    (r : Fin p → Fin m) (c : Fin q → Fin n)
    (hr : Function.Injective r) (hc : Function.Injective c) :
    energy (fun i j => A (r i) (c j)) =
      ∑ i ∈ univ.image r, ∑ j ∈ univ.image c, (A i j)^2 := by
  unfold energy rowEnergy
  rw [sum_image hr.injOn]
  apply sum_congr rfl
  intro i _
  rw [sum_image hc.injOn]

/-- If a nonzero cell is outside the chosen rectangular support, the total
    energy exceeds the selected rectangular energy by at least one. -/
theorem energy_off_rectangle {m n : ℕ} (A : Fin m → Fin n → ℤ)
    (S : Finset (Fin m)) (D : Finset (Fin n)) (i : Fin m) (j : Fin n)
    (hout : i ∉ S ∨ j ∉ D) (hne : A i j ≠ 0) :
    (∑ a ∈ S, ∑ b ∈ D, (A a b)^2) + 1 ≤ energy A := by
  have hs : ∀ a : Fin m, (∑ b ∈ D, (A a b)^2) ≤ rowEnergy (A a) :=
    fun _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hsq := rowEnergy_pos (A i) ⟨j,hne⟩
  rcases hout with hi | hj
  · have hbig : (∑ a ∈ insert i S, rowEnergy (A a)) ≤ energy A :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => rowEnergy_nonneg _)
    rw [sum_insert hi] at hbig
    have hle := sum_le_sum (s := S) (fun a _ => hs a)
    omega
  · by_cases hi : i ∈ S
    · let f : Fin m → ℤ := fun a => ∑ b ∈ D, (A a b)^2
      have hsub : (∑ b ∈ insert j D, (A i b)^2) ≤ rowEnergy (A i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      rw [sum_insert hj] at hsub
      have hone := rowEnergy_pos (fun _ : Fin 1 => A i j) ⟨0,hne⟩
      simp [rowEnergy] at hone
      have hbig : ∑ a ∈ S, rowEnergy (A a) ≤ energy A :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => rowEnergy_nonneg _)
      have hu : ∑ a ∈ S.erase i, f a ≤ ∑ a ∈ S.erase i, rowEnergy (A a) :=
        sum_le_sum (fun a _ => hs a)
      rw [← sum_erase_add S (fun a => rowEnergy (A a)) hi] at hbig
      change (∑ a ∈ S, f a) + 1 ≤ energy A
      rw [← sum_erase_add S f hi]
      unfold f at *
      omega
    · have hbig : (∑ a ∈ insert i S, rowEnergy (A a)) ≤ energy A :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => rowEnergy_nonneg _)
      rw [sum_insert hi] at hbig
      have hle := sum_le_sum (s := S) (fun a _ => hs a)
      omega

/-- All entries in an integer row of energy at most two have absolute value
    at most one. -/
theorem small_row_entry {n : ℕ} (v : Fin n → ℤ) (h : rowEnergy v ≤ 2)
    (j : Fin n) : |v j| ≤ 1 := by
  have hsq := (entry_le_rowEnergy v j).trans h
  rw [abs_le]
  constructor
  · by_contra! hn
    have hb : v j ≤ -2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -v j-2 by omega) (show 0 ≤ -v j+2 by omega)]
  · by_contra! hn
    have hb : 2 ≤ v j := by omega
    nlinarith [mul_nonneg (show 0 ≤ v j-2 by omega) (show 0 ≤ v j+2 by omega)]

theorem small_row_zero (v : Fin 3 → ℤ) (h : rowEnergy v ≤ 2) :
    ∃ j, v j = 0 := by
  by_contra! hn
  have hs : ∀ j : Fin 3, 1 ≤ (v j)^2 := by
    intro j
    rcases lt_or_gt_of_ne (hn j) with hj | hj
    · nlinarith [mul_nonneg (show 0 ≤ -v j-1 by omega) (show 0 ≤ -v j+1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ v j-1 by omega) (show 0 ≤ v j+1 by omega)]
  have hsum : (3:ℤ) ≤ rowEnergy v := by
    calc
      3 = ∑ _ : Fin 3, (1:ℤ) := by simp
      _ ≤ rowEnergy v := sum_le_sum (fun j _ => hs j)
  omega

theorem triple_abs_le_one (x y z : ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |x*y*z| ≤ 1 := by
  have hxs : x = -1 ∨ x = 0 ∨ x = 1 := by have := abs_le.mp hx; omega
  have hys : y = -1 ∨ y = 0 ∨ y = 1 := by have := abs_le.mp hy; omega
  have hzs : z = -1 ∨ z = 0 ∨ z = 1 := by have := abs_le.mp hz; omega
  rcases hxs with rfl|rfl|rfl <;> rcases hys with rfl|rfl|rfl <;>
    rcases hzs with rfl|rfl|rfl <;> norm_num

def detExpr3 (A : Fin 3 → Fin 3 → ℤ) : ℤ :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1
  - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0
  + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

set_option linter.unusedSimpArgs false in
/-- The three-by-three core replaces Hadamard in the sparse energy argument.
    Each row must have a zero; at most two of the six determinant terms survive. -/
theorem detExpr3_small (A : Fin 3 → Fin 3 → ℤ)
    (he : ∀ i, rowEnergy (A i) ≤ 2) : |detExpr3 A| ≤ 2 := by
  have e : ∀ i j, |A i j| ≤ 1 := fun i j => small_row_entry _ (he i) j
  obtain ⟨a,ha⟩ := small_row_zero (A 0) (he 0)
  obtain ⟨b,hb⟩ := small_row_zero (A 1) (he 1)
  obtain ⟨c,hc⟩ := small_row_zero (A 2) (he 2)
  have h1 := abs_le.mp (triple_abs_le_one _ _ _ (e 0 0) (e 1 1) (e 2 2))
  have h2 := abs_le.mp (triple_abs_le_one _ _ _ (e 0 0) (e 1 2) (e 2 1))
  have h3 := abs_le.mp (triple_abs_le_one _ _ _ (e 0 1) (e 1 0) (e 2 2))
  have h4 := abs_le.mp (triple_abs_le_one _ _ _ (e 0 1) (e 1 2) (e 2 0))
  have h5 := abs_le.mp (triple_abs_le_one _ _ _ (e 0 2) (e 1 0) (e 2 1))
  have h6 := abs_le.mp (triple_abs_le_one _ _ _ (e 0 2) (e 1 1) (e 2 0))
  unfold detExpr3
  rw [abs_le]
  have three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases three a with rfl|rfl|rfl <;> rcases three b with rfl|rfl|rfl <;>
    rcases three c with rfl|rfl|rfl <;>
    simp only [ha,hb,hc,zero_mul,mul_zero,sub_zero,add_zero,zero_add,zero_sub] at h1 h2 h3 h4 h5 h6 ⊢ <;> omega

#print axioms detExpr3_small
#print axioms unit_row
#print axioms small_energy_has_unit_row
#print axioms remove_energy
#print axioms energy_off_rectangle
end TernaryCut
