import RegularMinor
import RegularCofactor
import Mathlib.Tactic.NormNum

open Matrix Finset
open scoped BigOperators

namespace YeoRegular

noncomputable section

/-- The full regular block bound for an unsigned 0/1 adjacency matrix.
The weak reachability hypothesis refers to this concrete adjacency,
not to a separately assumed rank or determinant bound. -/
theorem regular_block_high_count {n : ℕ} (hn : 0 < n)
    (b q t : ℕ) (hb : 0 < b) (ht : 2 ≤ t) (hceil : b*t < b+q)
    (W : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h01 : ∀ i j, W i j = 0 ∨ W i j = 1)
    (hdiag : ∀ i, W i i = 0)
    (hrow : ∀ i, ∑ j, W i j = (2:ℤ)^b - 1)
    (hcol : ∀ j, ∑ i, W i j = (2:ℤ)^b - 1)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun a c => 0 < W a c ∨ 0 < W c a) i j) :
    2 * ATG.smithCount (b+q) (((2:ℤ)^b-1) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) - W)
      ≤ n+1 := by
  classical
  let d : ℝ := 2^b
  let U : Fin (n+1) → Fin (n+1) → ℝ := fun i j => W i j
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := ((2:ℤ)^b-1) • 1 - W
  let L : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := C.map Int.cast
  change 2 * ATG.smithCount (b+q) C ≤ n+1
  have hUr (i) : ∑ j, U i j = d-1 := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (hrow i)
    push_cast at hh
    exact hh
  have hUc (j) : ∑ i, U i j = d-1 := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (hcol j)
    push_cast at hh
    exact hh
  have hU (i j) : 0 ≤ U i j := by
    rcases h01 i j with h|h <;> simp [U,h]
  have hconn' (i j) : Relation.ReflTransGen
      (fun a c => 0 < U a c ∨ 0 < U c a) i j := by
    have hh := hconn i j
    induction hh with
    | refl => exact .refl
    | tail _ he ih =>
      exact .tail ih (by simpa [U] using he)
  have hL (i j) : L i j = (if i=j then d-1 else 0) - U i j := by
    change (((((2:ℤ)^b-1) * (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) i j) - W i j : ℤ) : ℝ) = _
    by_cases h : i=j
    · simp [U,d,Matrix.one_apply,h]
    · simp [U,h]
  have hLc (j) : ∑ i, L i j = 0 := by
    simp_rw [hL]
    rw [sum_sub_distrib, hUc]
    simp
  have hker (v : Fin (n+1) → ℝ) (hv : L *ᵥ v = 0) : ∃ c : ℝ, ∀ i, v i = c := by
    apply (harmonic_iff_constant U (d-1) v hU hUr hUc hconn').mp
    intro i
    have hf := congrFun hv i
    change (∑ j, L i j * v j) = 0 at hf
    simp_rw [hL, sub_mul] at hf
    rw [sum_sub_distrib] at hf
    simp [ite_mul] at hf
    linarith
  have hdetR := principal_minor_det_ne_zero L hLc hker
  have hdetI :
      (C.submatrix (Fin.castSucc : Fin n → Fin (n+1)) Fin.castSucc).det ≠ 0 := by
    intro hz
    apply hdetR
    change ((C.submatrix (Fin.castSucc : Fin n → Fin (n+1)) Fin.castSucc).map Int.cast).det = 0
    rw [← Int.cast_det, hz]
    norm_num
  have hterm (i j) : (L i j)^2 =
      (if i=j then (d-1)^2 else 0) + U i j := by
    by_cases h : i=j
    · subst j
      simp [hL, U, hdiag]
    · rcases h01 i j with hz|ho
      · simp [hL,h,U,hz]
      · simp [hL,h,U,ho]
  have hfull (i) : ∑ j, (L i j)^2 = d*(d-1) := by
    simp_rw [hterm]
    rw [sum_add_distrib, hUr]
    simp
    ring
  have hminor (i : Fin n) :
      ∑ j : Fin n, ((C.submatrix Fin.castSucc Fin.castSucc i j : ℤ) : ℝ)^2 ≤
        ((2 : ℝ)^b) * ((2 : ℝ)^b-1) := by
    change (∑ j : Fin n, (L i.castSucc j.castSucc)^2) ≤ d*(d-1)
    rw [← hfull i.castSucc, Fin.sum_univ_castSucc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact regular_minor_high_count C b q t (n+1) hb ht (by omega) hceil (by simp)
    Fin.castSucc Fin.castSucc hdetI hminor

end

end YeoRegular

#print axioms YeoRegular.regular_block_high_count

