import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace OASupportRank
open Finset
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {ι κ K : Type*} [Fintype ι] [Field K]

/-- If every column has at most s nonzero coordinates and every row is nonzero,
a basis of the column space must cover every row. -/
theorem card_le_rank_mul_support (M : Matrix ι κ K) (s : ℕ)
    (hcol : ∀ j, ((Finset.univ : Finset ι).filter fun i => M i j ≠ 0).card ≤ s)
    (hrow : ∀ i, ∃ j, M i j ≠ 0) :
    Fintype.card ι ≤ M.rank * s := by
  classical
  obtain ⟨B,hB,hcard,hspan,hind⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (Set.range M.col)
  let S (v : ι → K) := (Finset.univ : Finset ι).filter (fun i => v i ≠ 0)
  have hcover : (Finset.univ : Finset ι) ⊆ B.biUnion S := by
    intro i _
    by_contra hn
    have hz (v : ι → K) (hv : v ∈ B) : v i = 0 := by
      by_contra hh
      exact hn (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
    obtain ⟨j,hj⟩ := hrow i
    have hc : M.col j ∈ Submodule.span K (B : Set (ι → K)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨j,rfl⟩
    have hzSpan (v : ι → K) (hc : v ∈ Submodule.span K (B : Set (ι → K))) : v i = 0 := by
      induction hc using Submodule.span_induction with
      | mem x hx => exact hz x hx
      | zero => rfl
      | add x y hx hy hxx hyy => simp [hxx,hyy]
      | smul a x hx hxx => simp [hxx]
    exact hj (hzSpan _ hc)
  have hcols (v : ι → K) (hv : v ∈ B) : (S v).card ≤ s := by
    obtain ⟨j,rfl⟩ := hB hv
    exact hcol j
  have hRank : B.card = M.rank := hcard.trans (Matrix.finrank_span_range_col M)
  calc
    Fintype.card ι = (Finset.univ : Finset ι).card := by simp
    _ ≤ (B.biUnion S).card := card_le_card hcover
    _ ≤ ∑ v ∈ B, (S v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ B, s := sum_le_sum hcols
    _ = M.rank * s := by simp [hRank]

/-- The cyclic/convolution uncertainty estimate expressed as the rank of
the actual circulant-type matrix. Valid for any finite group. -/
theorem convolution_support_rank {G : Type*} [Group G] [Fintype G]
    (f : G → K) (hf : ∃ x, f x ≠ 0) :
    Fintype.card G ≤ (Matrix.of (fun i j : G => f (i * j⁻¹))).rank *
      ((Finset.univ : Finset G).filter fun x => f x ≠ 0).card := by
  classical
  apply card_le_rank_mul_support
  · intro j
    apply card_le_card_of_injOn (fun i => i*j⁻¹)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro a _ b _ h
      exact mul_right_cancel h
  · intro i
    obtain ⟨x,hx⟩ := hf
    refine ⟨x⁻¹*i,?_⟩
    simpa using hx

end
end OASupportRank
#print axioms OASupportRank.card_le_rank_mul_support

#print axioms OASupportRank.convolution_support_rank
