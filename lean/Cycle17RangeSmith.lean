import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

namespace Cycle17.RangeSmith

/-- Every integral matrix image admits integral coordinates in which membership
is equivalent to independent scalar divisibility, with zero slots allowed.
No diagonalization certificate is a hypothesis. -/
theorem exists_range_coordinates {n : ℕ} (C : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    ∃ (s : Fin n → ℤ) (U : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)),
      ∀ x, x ∈ LinearMap.range C ↔ ∀ i, s i ∣ U x i := by
  classical
  let N := LinearMap.range C
  let S := N.smithNormalForm (Pi.basisFun ℤ (Fin n))
  let B := S.2
  let s : Fin n → ℤ := fun i => if h : ∃ j, B.f j = i then B.a (Classical.choose h) else 0
  refine ⟨s, B.bM.equivFun, ?_⟩
  intro x
  constructor
  · intro hx i
    by_cases h : ∃ j, B.f j = i
    · let j := Classical.choose h
      have hj : B.f j = i := Classical.choose_spec h
      refine ⟨B.bN.repr ⟨x,hx⟩ j, ?_⟩
      have he := B.repr_apply_embedding_eq_repr_smul (m := ⟨x,hx⟩) (i := j)
      change B.bM.repr x i = s i * B.bN.repr ⟨x,hx⟩ j
      have hs : s i = B.a j := by simp [s, dite_eq_left h, j]
      rw [hs, ← hj]
      rw [map_smul, smul_apply, smul_eq_mul] at he
      exact he
    · have hi : i ∉ Set.range B.f := h
      have he := B.repr_eq_zero_of_notMem_range ⟨x,hx⟩ hi
      exact ⟨0, by simpa [s, dite_eq_right h] using he⟩
  · intro hx
    have ha (j : Fin S.1) : B.a j ∣ B.bM.equivFun x (B.f j) := by
      have h : ∃ k, B.f k = B.f j := ⟨j,rfl⟩
      have hj : Classical.choose h = j := B.f.injective (Classical.choose_spec h)
      simpa [s, dite_eq_left h, hj] using hx (B.f j)
    choose c hc using ha
    let y : N := ∑ j, c j • B.bN j
    have hy : (y : Fin n → ℤ) = x := by
      apply B.bM.equivFun.injective
      funext i
      by_cases h : ∃ j, B.f j = i
      · obtain ⟨j, rfl⟩ := h
        have hyj : B.bN.repr y j = c j := by simp [y, Finsupp.single_apply]
        have he := B.repr_apply_embedding_eq_repr_smul (m := y) (i := j)
        rw [map_smul, smul_apply, smul_eq_mul, hyj] at he
        change B.bM.repr (y : Fin n → ℤ) (B.f j) = B.bM.repr x (B.f j)
        rw [he]
        exact (hc j).symm
      · have hz : B.bM.equivFun x i = 0 := by
          simpa [s, dite_eq_right h] using hx i
        have hi : i ∉ Set.range B.f := h
        rw [hz]
        exact B.repr_eq_zero_of_notMem_range y hi
    rw [← hy]
    exact y.property

#print axioms exists_range_coordinates
end Cycle17.RangeSmith
