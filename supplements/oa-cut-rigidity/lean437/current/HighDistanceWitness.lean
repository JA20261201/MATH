import OAGeneralRigidity

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity
namespace HighDistanceWitness
universe u
variable {α : Type u} {k : ℕ}

/-- Removing any prescribed number of support words gives a tensor with the
remaining coordinate decomposition and exactly the claimed integer energy. -/
theorem deletion_witness [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] (d Q : ℤ) (j : ℕ)
    (hj : j ≤ Fintype.card (Code T)) :
    ∃ (V : Tensor k α) (B R : Word k α → ℤ),
      OAEnergy.energy R = j * d.natAbs ^ 2 ∧
      (∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
        ((d*Q : ℤ) : ℂ) * (B w : ℂ)) ∧
      CPAtMost V (Fintype.card (Code T) - j) := by
  classical
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Code T))) (by simpa using hj)
  let U : Word k α → Prop := fun w => ∃ h : T w, (⟨w,h⟩ : Code T) ∈ S
  let P : Word k α → Prop := fun w => T w ∧ ¬ U w
  let R : Word k α → ℤ := fun w => if U w then -d else 0
  let V := indicator P
  have hU : U = fun w => w ∈ S.image Subtype.val := by
    funext w
    apply propext
    constructor
    · rintro ⟨h,hs⟩
      exact Finset.mem_image.mpr ⟨⟨w,h⟩, hs, rfl⟩
    · intro hw
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨a.property,ha⟩
  refine ⟨V,fun _ => 0,R,?_,?_,?_⟩
  · unfold OAEnergy.energy
    simp_rw [R,hU]
    have he : ∀ w : Word k α, (if w ∈ S.image Subtype.val then -d else 0).natAbs ^ 2 =
      if w ∈ S.image Subtype.val then d.natAbs^2 else 0 := by
      intro w
      split_ifs <;> simp
    simp_rw [he]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hf : (Finset.univ.filter (fun w => w ∈ S.image Subtype.val)) = S.image Subtype.val := by
      ext w
      simp
    rw [hf,Finset.card_image_of_injective S Subtype.val_injective,hS]
    rfl
  · intro w
    by_cases hw : T w
    · by_cases hu : U w <;> simp [V,P,R,indicator,hw,hu]
    · have hu : ¬ U w := fun h => hw h.choose
      simp [V,P,R,indicator,hw,hu]
  · have hcard : Fintype.card (Code P) = Fintype.card (Code T) - j := by
      let e : Code P ≃ {a : Code T // a ∉ S} :=
        { toFun := fun a => ⟨⟨a.val,a.property.1⟩,fun h => a.property.2 ⟨a.property.1,h⟩⟩
          invFun := fun a => ⟨a.val.val, a.val.property, fun h => a.property (by obtain ⟨_,hs⟩ := h; exact hs)⟩
          left_inv := fun a => by apply Subtype.ext; rfl
          right_inv := fun a => by apply Subtype.ext; rfl }
      rw [Fintype.card_congr e, Fintype.card_subtype_compl]
      simp [hS]
    rw [← hcard]
    exact cp_upper_support P

end HighDistanceWitness
#print axioms HighDistanceWitness.deletion_witness
