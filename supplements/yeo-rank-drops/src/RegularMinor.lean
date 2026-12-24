import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import ATG.DetBound
import ATG.Smith
import RegularHarmonic

open Matrix Finset
open scoped BigOperators

namespace YeoRegular

variable {ι : Type*} [Fintype ι]

-- Formal bridge from a nonzero codimension-one minor to its forced
-- dyadic Smith divisor. This uses the exact prior modulus-lift theorem
-- and determinant divisibility theorem, not a new Smith hypothesis.
theorem minor_dvd_high_smith
    (C : Matrix ι ι ℤ) (p ℓ : ℕ) (hcard : Fintype.card ι = ℓ)
    (hr : Fin (ℓ-1) → ι) (hc : Fin (ℓ-1) → ι)
    (hh : 0 < ATG.smithCount p C) :
    (2 : ℤ)^(p*(ATG.smithCount p C-1)) ∣ (C.submatrix hr hc).det := by
  classical
  obtain ⟨K, hK⟩ := ATG.smith_exists_lift p C _ le_rfl
  let N : ℤ := 2^p
  have hsub := Matrix.rank_submatrix_le ((C + N • K).map (fun z => (z : ℝ))) hr hc
  have heq : ((C.submatrix hr hc + N • K.submatrix hr hc).map (fun z => (z : ℝ))) =
      ((C + N • K).map (fun z => (z : ℝ))).submatrix hr hc := by
    ext i j
    rfl
  have hrank : ((C.submatrix hr hc + N • K.submatrix hr hc).map (fun z => (z : ℝ))).rank +
      (ATG.smithCount p C-1) ≤ ℓ-1 := by
    rw [heq]
    change ((C + N • K).map (fun z => (z : ℝ))).rank + ATG.smithCount p C ≤ Fintype.card ι at hK
    omega
  have hdiv := ATG.dvd_pow_rank (C.submatrix hr hc) (K.submatrix hr hc)
    N (ATG.smithCount p C-1) hrank
  simpa only [N, ← pow_mul] using hdiv

-- The numeric Hadamard estimate, with exactly the squared row bound
-- d(d-1) available in a sign-conjugate regular component.
theorem minor_det_lt_power
    {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : 1 ≤ d)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hrow : ∀ i, ∑ j, (M i j)^2 ≤ d * (d-1)) :
    |M.det| < d^n := by
  let v : Fin n → ℝ := fun _ => d - 1/2
  have hv (i) : 0 ≤ v i := by dsimp [v]; linarith
  have hs (i) : ∑ j, (M i j)^2 ≤ (v i)^2 := by
    dsimp [v]
    have h := hrow i
    nlinarith
  have hdet := ATG.det_bound M v hv hs
  have hprod : ∏ i, v i = (d-1/2)^n := by simp [v]
  rw [hprod] at hdet
  have hp : (d-1/2)^n < d^n := by
    apply pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  exact hdet.trans_lt hp

-- This derives the high Smith count bound from the exact existing
-- arithmetic tool and a nonzero minor (existence to be bridged separately).
theorem regular_minor_high_count
    (C : Matrix ι ι ℤ) (b q t ell : ℕ)
    (hb : 0 < b) (ht : 2 ≤ t) (hl : 2 ≤ ell)
    (hceil : b*t < b+q) (hcard : Fintype.card ι = ell)
    (r c : Fin (ell-1) → ι)
    (hnonzero : (C.submatrix r c).det ≠ 0)
    (hrow : ∀ i : Fin (ell-1),
      ∑ j, ((C.submatrix r c i j : ℤ) : ℝ)^2 ≤
        ((2 : ℝ)^b) * ((2 : ℝ)^b - 1)) :
    2 * ATG.smithCount (b+q) C ≤ ell := by
  classical
  by_cases hzero : ATG.smithCount (b+q) C = 0
  · simp [hzero]
  have hpos : 0 < ATG.smithCount (b+q) C := Nat.pos_of_ne_zero hzero
  have hdvd := minor_dvd_high_smith C (b+q) ell hcard r c hpos
  obtain ⟨u, hu⟩ := hdvd
  have hu' : u ≠ 0 := by
    intro hz
    apply hnonzero
    simp [hu, hz]
  have hunit : (1 : ℤ) ≤ |u| := by
    have hh := abs_pos.mpr hu'
    omega
  let h := ATG.smithCount (b+q) C
  have habs : (2 : ℝ)^((b+q)*(h-1)) ≤
      |((C.submatrix r c).det : ℝ)| := by
    rw [hu]
    push_cast
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hunit)
  have hD : (1 : ℝ) ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hsmall := minor_det_lt_power (n:=ell-1) (by omega) ((2 : ℝ)^b) hD
    ((C.submatrix r c).map (fun z => (z : ℝ))) hrow
  rw [← Int.cast_det, ← pow_mul] at hsmall
  have hpow : (2 : ℝ)^((b+q)*(h-1)) < (2 : ℝ)^(b*(ell-1)) :=
    habs.trans_lt hsmall
  have hpow' : (b+q)*(h-1) < b*(ell-1) := by
    by_contra! hn
    exact (not_le_of_gt hpow) (pow_le_pow_right₀ (by norm_num) hn)
  exact high_count_bound hb ht hl hpos hceil hpow'

end YeoRegular

#print axioms YeoRegular.minor_dvd_high_smith
#print axioms YeoRegular.minor_det_lt_power
#print axioms YeoRegular.regular_minor_high_count

