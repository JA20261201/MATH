import NoThreeWalkMatrix

namespace OASpectrumMatrix
open Matrix Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- An arbitrary set of deleted indices can be charged by its size. The
support condition is needed only within the retained principal submatrix. -/
theorem no_three_walk_rank_lower_after_deletion {p W : ℤ} (b : ℕ)
    (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^(3*b+1) ∣ W)
    (a : ι → ℤ) (N K : Matrix ι ι ℤ) (D : Finset ι)
    (hpath : ∀ i j k l, i ∉ D → j ∉ D → k ∉ D → l ∉ D →
      N i j ≠ 0 → N j k ≠ 0 → N k l = 0) :
    Fintype.card ι ≤ ((diagonal a + N + W • K).map (fun z : ℤ => (z : ℂ))).rank +
      (Finset.univ.filter fun i => p^(b+1) ∣ a i).card + D.card := by
  classical
  let G := (Finset.univ : Finset ι) \ D
  let S : Matrix G G ℤ := diagonal (fun i : G => a i.val) +
    N.submatrix Subtype.val Subtype.val + W • K.submatrix Subtype.val Subtype.val
  have missing (i : G) : i.val ∉ D := (Finset.mem_sdiff.mp i.property).2
  have hsubpath (i j k l : G) (hij : N i.val j.val ≠ 0) (hjk : N j.val k.val ≠ 0) :
    N k.val l.val = 0 := hpath _ _ _ _ (missing i) (missing j) (missing k) (missing l) hij hjk
  have hS := no_three_walk_rank_lower (ι := G) b hp hp2 hW (fun i : G => a i.val)
    (N.submatrix Subtype.val Subtype.val) (K.submatrix Subtype.val Subtype.val) hsubpath
  change Fintype.card G ≤ (S.map (fun z : ℤ => (z : ℂ))).rank +
    (Finset.univ.filter fun i : G => p^(b+1) ∣ a i.val).card at hS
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
  rw [←eq] at hsub
  have hbad : ((Finset.univ : Finset G).filter fun i => p^(b+1) ∣ a i.val).card ≤
      (Finset.univ.filter fun i : ι => p^(b+1) ∣ a i).card := by
    apply Finset.card_le_card_of_injOn (fun i => i.val)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ he
      exact Subtype.ext he
  rw [Fintype.card_coe] at hS
  have hG : G.card + D.card = Fintype.card ι :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  omega

end OASpectrumMatrix

#print axioms OASpectrumMatrix.no_three_walk_rank_lower_after_deletion
