import RegularBlock

open Matrix Finset
open scoped BigOperators

namespace YeoRegular
noncomputable section

variable {ι : Type*} [Fintype ι]
theorem regular_minor_exponent_bound
    (C : Matrix ι ι ℤ) (b q t ell : ℕ)
    (_hb : 0 < b) (hl : 2 ≤ ell)
    (hceil : b*t < b+q) (hcard : Fintype.card ι = ell)
    (r c : Fin (ell-1) → ι)
    (hnonzero : (C.submatrix r c).det ≠ 0)
    (hrow : ∀ i : Fin (ell-1),
      ∑ j, ((C.submatrix r c i j : ℤ) : ℝ)^2 ≤
        ((2 : ℝ)^b) * ((2 : ℝ)^b - 1)) :
    t * (ATG.smithCount (b+q) C - 1) < ell - 1 := by
  classical
  by_cases hzero : ATG.smithCount (b+q) C = 0
  · simp [hzero]; omega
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
  have hm : b * (t * (h - 1)) ≤ (b+q)*(h-1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hceil.le
  have hlt := hm.trans_lt hpow'
  by_contra! hwrong
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_left b hwrong)


theorem regular_block_exponent_bound {n : ℕ} (hn : 0 < n)
    (b q t : ℕ) (hb : 0 < b) (hceil : b*t < b+q)
    (W : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h01 : ∀ i j, W i j = 0 ∨ W i j = 1)
    (hdiag : ∀ i, W i i = 0)
    (hrow : ∀ i, ∑ j, W i j = (2:ℤ)^b - 1)
    (hcol : ∀ j, ∑ i, W i j = (2:ℤ)^b - 1)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun a c => 0 < W a c ∨ 0 < W c a) i j) :
    t * (ATG.smithCount (b+q) (((2:ℤ)^b-1) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) - W) - 1)
      < n := by
  classical
  let d : ℝ := 2^b
  let U : Fin (n+1) → Fin (n+1) → ℝ := fun i j => W i j
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := ((2:ℤ)^b-1) • 1 - W
  let L : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := C.map Int.cast
  change t * (ATG.smithCount (b+q) C - 1) < n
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
  exact regular_minor_exponent_bound C b q t (n+1) hb (by omega) hceil (by simp)
    Fin.castSucc Fin.castSucc hdetI hminor


/-- For the residual -I-W of a 0/1 regular adjacency, the total
integer squared Frobenius energy is exactly d times the block size. -/
theorem unsigned_regular_energy {n : ℕ} (b : ℕ)
    (W : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (h01 : ∀ i j, W i j = 0 ∨ W i j = 1)
    (hdiag : ∀ i, W i i = 0)
    (hrow : ∀ i, ∑ j, W i j = (2:ℤ)^b-1) :
    ∑ i, ∑ j, ((- (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) - W) i j)^2
      = (2:ℤ)^b*(n+1) := by
  classical
  let A := - (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) - W
  change ∑ i, ∑ j, (A i j)^2 = _
  have hterm (i j) : (A i j)^2 = (if i=j then (1:ℤ) else 0) + W i j := by
    by_cases h : i=j
    · subst j
      simp [A,hdiag]
    · rcases h01 i j with hz|ho
      · simp [A,h,hz]
      · simp [A,h,ho]
  have hr (i : Fin (n+1)) : ∑ j, (A i j)^2 = (2:ℤ)^b := by
    simp_rw [hterm]
    rw [sum_add_distrib,hrow]
    simp
  simp_rw [hr]
  simp [mul_comm]

end
end YeoRegular
#print axioms YeoRegular.regular_minor_exponent_bound
#print axioms YeoRegular.regular_block_exponent_bound

#print axioms YeoRegular.unsigned_regular_energy
