import SpectrumMatrix

/-! A matrix lift criterion with arbitrary integer off-diagonal coefficients.
The residual directed graph has no three-edge directed walk (including walks
with repeated vertices). The proof uses three levels of exact row divisibility,
not a matrix inverse or a bound on the size of the entries. -/
namespace OASpectrumMatrix
open Matrix Finset

/-- Cancelling at most b p-factors from a product with a diagonal whose
p-adic order is at most b. -/
theorem cancel_bounded_prime_power {p a x : ℤ} (hp : Prime p) (b n : ℕ)
    (ha : ¬p^(b+1) ∣ a) (h : p^(b+n) ∣ a*x) : p^n ∣ x := by
  induction b generalizing a with
  | zero =>
    simpa using (hp.pow_dvd_of_dvd_mul_left n (by simpa using ha) (by simpa using h))
  | succ b ih =>
    by_cases hpa : p ∣ a
    · obtain ⟨z, rfl⟩ := hpa
      have hz : ¬p^(b+1) ∣ z := by
        intro hh
        apply ha
        rw [show b.succ+1 = (b+1)+1 by omega,pow_succ,mul_comm]
        exact mul_dvd_mul_left p hh
      have hh : p^(b+n) ∣ z*x := by
        have hp' : p^((b+n)+1) ∣ p*(z*x) := by
          simpa [show b.succ+n = (b+n)+1 by omega, mul_assoc] using h
        rw [pow_succ, mul_comm _ p] at hp'
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp hp'
      exact ih hz hh
    · apply hp.pow_dvd_of_dvd_mul_left n hpa
      exact dvd_trans (pow_dvd_pow p (by omega)) h

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A genuinely integral-matrix nonsingularity criterion. All three iterations
of the divisibility argument operate on the actual integer kernel vector. -/
theorem no_three_walk_lift_det_ne_zero {p W : ℤ} (b : ℕ)
    (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^(3*b+1) ∣ W)
    (a : ι → ℤ) (ha : ∀ i, ¬ p^(b+1) ∣ a i)
    (N K : Matrix ι ι ℤ)
    (hpath : ∀ i j k l, N i j ≠ 0 → N j k ≠ 0 → N k l = 0) :
    (diagonal a + N + W • K).det ≠ 0 := by
  apply det_of_divisible_kernel hp2
  intro x hx
  have hrow (i : ι) : a i*x i + (N *ᵥ x) i + W*(K *ᵥ x) i=0 := by
    have eq := congrFun hx i
    simpa only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_diagonal,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using eq
  have rowDiv (n : ℕ) (hle : b+n ≤ 3*b+1) (i : ι)
      (hN : ∀ j, N i j ≠ 0 → p^(b+n) ∣ x j) : p^n ∣ x i := by
    apply cancel_bounded_prime_power hp b n (ha i)
    have hpW : p^(b+n) ∣ W := dvd_trans (pow_dvd_pow p hle) hW
    have hsum : p^(b+n) ∣ (N *ᵥ x) i := by
      rw [Matrix.mulVec, dotProduct]
      apply Finset.dvd_sum
      intro j _
      by_cases hh : N i j = 0
      · simp [hh]
      · exact dvd_mul_of_dvd_right (hN j hh) _
    have heq : a i*x i = -((N *ᵥ x) i + W*(K *ᵥ x) i) := by have := hrow i; omega
    rw [heq]
    exact dvd_neg.mpr (dvd_add hsum (dvd_mul_of_dvd_left hpW _))
  have leaf (i : ι) (hi : ∀ j, N i j = 0) : p^(2*b+1) ∣ x i := by
    apply rowDiv (2*b+1) (by omega) i
    intro j hne
    exact (hne (hi j)).elim
  have depthOne (i : ι) (hi : ∀ j k, N i j ≠ 0 → N j k = 0) : p^(b+1) ∣ x i := by
    apply rowDiv (b+1) (by omega) i
    intro j hne
    simpa [show b+(b+1)=2*b+1 by omega] using leaf j (fun k => hi j k hne)
  intro i
  have H := rowDiv 1 (by omega) i (fun j hne =>
    depthOne j (fun k l hjk => hpath i j k l hne hjk))
  simpa using H

/-- Delete only diagonal weights divisible by p^(b+1). Offdiagonal entries
may have any size, subject to the graph support condition. -/
theorem no_three_walk_rank_lower {p W : ℤ} (b : ℕ)
    (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^(3*b+1) ∣ W)
    (a : ι → ℤ) (N K : Matrix ι ι ℤ)
    (hpath : ∀ i j k l, N i j ≠ 0 → N j k ≠ 0 → N k l = 0) :
    Fintype.card ι ≤ ((diagonal a + N + W • K).map (fun z : ℤ => (z : ℂ))).rank +
      (Finset.univ.filter fun i => p^(b+1) ∣ a i).card := by
  classical
  let G := (Finset.univ : Finset ι).filter fun i => ¬p^(b+1) ∣ a i
  let Bad := (Finset.univ : Finset ι).filter fun i => p^(b+1) ∣ a i
  let S : Matrix G G ℤ := diagonal (fun i : G => a i.val) +
    N.submatrix Subtype.val Subtype.val + W • K.submatrix Subtype.val Subtype.val
  have hdet : S.det ≠ 0 := no_three_walk_lift_det_ne_zero (ι := G) b hp hp2 hW _
    (fun i : G => (Finset.mem_filter.mp i.property).2) _ _
    (fun i j k l hij hjk => hpath i.val j.val k.val l.val hij hjk)
  have hdc : (S.map (fun z : ℤ => (z : ℂ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdc)
  have hr := Matrix.rank_of_isUnit _ hu
  have eq : S.map (fun z : ℤ => (z : ℂ)) =
      ((diagonal a + N + W • K).map (fun z : ℤ => (z : ℂ))).submatrix
        (fun i : G => i.val) (fun i : G => i.val) := by
    ext i j
    simp only [S, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j; simp
    · have hv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      simp [hij,hv,diagonal]
  have hsub := Matrix.rank_submatrix_le ((diagonal a + N + W • K).map (fun z : ℤ => (z : ℂ)))
    (fun i : G => i.val) (fun i : G => i.val)
  rw [←eq,hr,Fintype.card_coe] at hsub
  have hc : Bad.card + G.card = Fintype.card ι :=
    (Finset.card_filter_add_card_filter_not (s:=univ) (fun i : ι => p^(b+1) ∣ a i))
  change Fintype.card ι ≤ _ + Bad.card
  omega

end OASpectrumMatrix

#print axioms OASpectrumMatrix.cancel_bounded_prime_power
#print axioms OASpectrumMatrix.no_three_walk_lift_det_ne_zero
#print axioms OASpectrumMatrix.no_three_walk_rank_lower
