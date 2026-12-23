import CHBase
import Mathlib.Combinatorics.Hall.Finite

/-!
# A matching from boundary saturation

This is the Hall step in the proof of Theorem 1 of Bourneuf, Charbit,
Coulomb and Thomassé, *A short proof of Seymour's Second Neighborhood
Conjecture* (arXiv:2611.32872). No orientation hypothesis is needed here.
-/

open Finset
open scoped Classical
namespace CH

/-- Enlarging H by any subset of U cannot decrease its boundary. Thus the
vertices of U have distinct representatives in their closed out-neighborhoods
outside the closed out-neighborhood of H. -/
theorem boundary_matching {α : Type*} [DecidableEq α] {G : α → α → Prop}
    {V H U : Finset α} (hs : H ⊆ V) (us : U ⊆ V) (du : Disjoint H U)
    (sat : ∀ S ⊆ U, (bd G V H).card ≤ (bd G V (H ∪ S)).card) :
    ∃ f : α → α, Set.InjOn f (↑U : Set α) ∧
      ∀ u ∈ U, f u ∈ reach G V {u} ∧ f u ∉ reach G V H := by
  let candidates : U → Finset α := fun u => reach G V {u.val} \ reach G V H
  have hall (I : Finset U) : I.card ≤ (I.biUnion candidates).card := by
    let S := I.image Subtype.val
    have su : S ⊆ U := image_subset_iff.mpr (fun u _ => u.property)
    have sc : S.card = I.card := card_image_of_injective I Subtype.coe_injective
    have union_size := card_union_of_disjoint (Disjoint.mono_right su du)
    have cover : reach G V (H ∪ S) ⊆ reach G V H ∪ I.biUnion candidates := by
      intro w hw
      by_cases old : w ∈ reach G V H
      · exact mem_union_left _ old
      have hwV := (mem_filter.mp hw).1
      have via : ∃ v ∈ S, w ∈ reach G V {v} := by
        rcases (mem_filter.mp hw).2 with hw' | ⟨v,hv,he⟩
        · rcases mem_union.mp hw' with hwH | hwS
          · exact (old (mem_filter.mpr ⟨hwV, Or.inl hwH⟩)).elim
          · exact ⟨w,hwS,mem_filter.mpr ⟨hwV,Or.inl (mem_singleton_self w)⟩⟩
        · rcases mem_union.mp hv with hvH | hvS
          · exact (old (mem_filter.mpr ⟨hwV, Or.inr ⟨v,hvH,he⟩⟩)).elim
          · exact ⟨v,hvS,mem_filter.mpr ⟨hwV,Or.inr ⟨v,mem_singleton_self v,he⟩⟩⟩
      obtain ⟨v,hv,hvw⟩ := via
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨hvw,old⟩⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    have start := bd_card G hs
    have finish := bd_card G (union_subset hs (su.trans us))
    have monotone := sat S su
    omega
  obtain ⟨g,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' candidates).mp hall
  let f := fun u : α => if h : u ∈ U then g ⟨u,h⟩ else u
  have eq (u : α) (hu : u ∈ U) : f u = g ⟨u,hu⟩ := by simp [f,hu]
  refine ⟨f, ?_, ?_⟩
  · intro u hu v hv h
    rw [eq u hu, eq v hv] at h
    exact congrArg Subtype.val (inj h)
  · intro u hu
    rw [eq u hu]
    exact mem_sdiff.mp (mem ⟨u,hu⟩)

end CH

#print axioms CH.boundary_matching
