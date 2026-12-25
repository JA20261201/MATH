import NoThreeWalkAfterDeletion

/-! Exact integer-matrix transfer at intermediate modulus precision.
The retained directed graph admits no walk of two edges. -/
namespace OASpectrumMatrix
open Matrix Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem no_two_walk_lift_det_ne_zero {p W : ℤ} (b : ℕ)
    (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^(2*b+1) ∣ W)
    (a : ι → ℤ) (ha : ∀ i, ¬ p^(b+1) ∣ a i)
    (N K : Matrix ι ι ℤ)
    (hpath : ∀ i j k, N i j ≠ 0 → N j k = 0) :
    (diagonal a + N + W • K).det ≠ 0 := by
  apply det_of_divisible_kernel hp2
  intro x hx
  have hrow (i : ι) : a i*x i + (N *ᵥ x) i + W*(K *ᵥ x) i=0 := by
    have eq := congrFun hx i
    simpa only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_diagonal,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using eq
  have rowDiv (n : ℕ) (hle : b+n ≤ 2*b+1) (i : ι)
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
  have leaf (i : ι) (hi : ∀ j, N i j = 0) : p^(b+1) ∣ x i := by
    apply rowDiv (b+1) (by omega) i
    intro j hne
    exact (hne (hi j)).elim
  intro i
  have H := rowDiv 1 (by omega) i (fun j hne => leaf j (fun k => hpath i j k hne))
  simpa using H

/-- Retain the indices outside a prescribed deletion set and outside the
bad diagonal set. Their principal minor remains invertible for every
integer lift of the modulus. -/
theorem no_two_walk_rank_lower_after_deletion {p W : ℤ} (b : ℕ)
    (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^(2*b+1) ∣ W)
    (a : ι → ℤ) (N K : Matrix ι ι ℤ) (D : Finset ι)
    (hpath : ∀ i j k, i ∉ D → j ∉ D → k ∉ D →
      N i j ≠ 0 → N j k = 0) :
    Fintype.card ι ≤ ((diagonal a + N + W • K).map (fun z : ℤ => (z : ℂ))).rank +
      (Finset.univ.filter fun i => p^(b+1) ∣ a i).card + D.card := by
  classical
  let Bad := (Finset.univ : Finset ι).filter fun i => p^(b+1) ∣ a i
  let G := (Finset.univ : Finset ι) \ (D ∪ Bad)
  let S : Matrix G G ℤ := diagonal (fun i : G => a i.val) +
    N.submatrix Subtype.val Subtype.val + W • K.submatrix Subtype.val Subtype.val
  have missing (i : G) : i.val ∉ D ∧ i.val ∉ Bad := not_or.mp (fun he =>
    (Finset.mem_sdiff.mp i.property).2 (Finset.mem_union.mpr he))
  have hgood (i : G) : ¬p^(b+1) ∣ a i.val := by simpa [Bad] using (missing i).2
  have hdet : S.det ≠ 0 := no_two_walk_lift_det_ne_zero (ι := G) b hp hp2 hW _
    hgood _ _ (fun i j k hij => hpath i.val j.val k.val (missing i).1
      (missing j).1 (missing k).1 hij)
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
  have hG : G.card + (D ∪ Bad).card = Fintype.card ι :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  have hDB := Finset.card_union_le D Bad
  change Fintype.card ι ≤ _ + Bad.card + D.card
  omega

end OASpectrumMatrix
#print axioms OASpectrumMatrix.no_two_walk_lift_det_ne_zero
#print axioms OASpectrumMatrix.no_two_walk_rank_lower_after_deletion
