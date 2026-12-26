import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

noncomputable section
open scoped BigOperators Matrix
namespace PairRank
variable {K I J T : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]

omit [Fintype I] in
/-- If one flattening saturates its CP rank bound, its column space is
exactly its summands' projected factor space; the complementary pair map
is surjective so no extra span membership hypothesis is needed. -/
theorem saturated (U : Matrix I T K) (V : Matrix T J K)
    (h : Fintype.card T ≤ (U*V).rank) :
    Function.Injective U.mulVec ∧ Function.Surjective V.mulVec ∧
      LinearMap.range (U*V).mulVecLin = LinearMap.range U.mulVecLin := by
  classical
  have hU : Fintype.card T ≤ U.rank := h.trans (Matrix.rank_mul_le_left _ _)
  have hV := Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    (le_antisymm (Matrix.rank_le_card_height V) (h.trans (Matrix.rank_mul_le_right _ _)))
  refine ⟨Matrix.mulVec_injective_iff.mpr ?_, hV, ?_⟩
  · apply linearIndependent_iff_card_le_finrank_span.mpr
    simpa only [Set.finrank, Matrix.finrank_span_range_col] using hU
  · rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    have hv : LinearMap.range V.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hV
    simp [hv]

omit [Fintype J] in
/-- Rational nullity is at least complex nullity: choose independent
rational columns and extend them without any rank-normal-form assumption. -/
theorem rank_le_scalar_extension {L : Type} [Field L] [Algebra K L] (C : Matrix I J K) :
    C.rank ≤ (C.map (algebraMap K L)).rank := by
  classical
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range C.col)
  let u := fun i => algebraMap K L ∘ f i
  have hu : LinearIndependent L u := linearIndependent_algebraMap_comp_iff.mpr hi
  have hs : Set.range u ⊆ Set.range (C.map (algebraMap K L)).col := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := hf i
    exact ⟨j, by funext k; change algebraMap K L (C.col j k) = algebraMap K L (f i k); rw [hj]⟩
  have z := Submodule.finrank_mono (Submodule.span_mono (R := L) hs)
  have ht := (linearIndependent_iff_card_le_finrank_span.mp hu).trans z
  change Fintype.card (Fin C.rank) ≤ (C.map (algebraMap K L)).rank at ht
  rwa [Fintype.card_fin] at ht

theorem ker_descent {L : Type} [Field L] [Algebra K L] (C : Matrix I J K) :
    Module.finrank L (LinearMap.ker (C.map (algebraMap K L)).mulVecLin) ≤
      Module.finrank K (LinearMap.ker C.mulVecLin) := by
  have a := C.mulVecLin.finrank_range_add_finrank_ker
  have b := (C.map (algebraMap K L)).mulVecLin.finrank_range_add_finrank_ker
  simp only [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at a b
  have d := rank_le_scalar_extension (L := L) C
  omega

end PairRank
#print axioms PairRank.saturated
#print axioms PairRank.ker_descent
