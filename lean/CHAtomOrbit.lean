import CHAtomTight

/-!
# Recognizing the blocks and their quotient

The block of a vertex is determined by its number of common successors
with the other vertices. Thus all automorphisms permute the blocks,
even when the partition was supplied without a group action.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

/-- The quotient relation on distinct blocks. -/
def blockEdge (R : α → α → Prop) (J K : Finset α) : Prop :=
  J ≠ K ∧ ∃ x ∈ J, ∃ y ∈ K, R x y

namespace Blocks.Tight

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V J K : Finset α}
    {r : ℕ} {p : Blocks R V r} {x y : α}

variable (h : p.Tight)
include h

private theorem few_common (hj : J ∈ p.parts) (hk : K ∈ p.parts)
    (hx : x ∈ J) (hy : y ∈ K) (ne : J ≠ K) (e : R x y) :
    (out R V x ∩ out R V y).card < p.κ := by
  let S := out R V x ∩ out R V y
  have all := h.complete hj hk ne hx hy e
  have sk := (p.part K hk).1
  have bound : S ∪ K ⊆ bd R V J := by
    rw [← h.external hj hx]
    refine union_subset ?_ ?_
    · intro z hz
      obtain ⟨zx,zy⟩ := mem_inter.mp hz
      refine mem_sdiff.mpr ⟨zx,fun zj => ?_⟩
      exact h.o z ((p.part J hj).1 zj) y (sk hy) (all z zj y hy) (mem_filter.mp zy).2
    · intro z hz
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sk hz,all x hx z hz⟩,
        fun zj => disjoint_left.mp (p.disj J hj K hk ne) zj hz⟩
  have sub : S ∩ K ⊆ out R K y := by
    intro z hz
    obtain ⟨zs,zk⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨zk,(mem_filter.mp (mem_inter.mp zs).2).2⟩
  have cap := card_le_card bound
  have i := card_le_card sub
  have := card_union_add_card_inter S K
  have := p.inner_lt h.o h.f
  obtain ⟨_,kh,_,gk,_⟩ := p.part K hk
  have := (gk y hy).1
  have := (p.part J hj).2.2.2.2
  change S.card < p.κ
  omega

private theorem common_sub (hj : J ∈ p.parts) (hk : K ∈ p.parts)
    (hx : x ∈ J) (hy : y ∈ K) (ne : J ≠ K) (miss : ¬ R y x) :
    out R V x ∩ out R V y ⊆ bd R V J := by
  rw [← h.external hj hx]
  intro z hz
  obtain ⟨zx,zy⟩ := mem_inter.mp hz
  exact mem_sdiff.mpr ⟨zx,fun zj =>
    miss (h.complete hk hj (Ne.symm ne) hy zj (mem_filter.mp zy).2 y hy x hx)⟩

/-- The atom partition can be recovered from the graph alone. -/
theorem recognize (hj : J ∈ p.parts) (hk : K ∈ p.parts)
    (hx : x ∈ J) (hy : y ∈ K) :
    J = K ↔ p.κ ≤ (out R V x ∩ out R V y).card := by
  constructor
  · rintro rfl
    have sub : bd R V J ⊆ out R V x ∩ out R V y := by
      exact subset_inter (by rw [← h.external hj hx]; exact sdiff_subset)
        (by rw [← h.external hj hy]; exact sdiff_subset)
    rw [← (p.part J hj).2.2.2.2]
    exact card_le_card sub
  intro many
  by_contra ne
  have xy : ¬ R x y := fun e => (not_lt_of_ge many) (h.few_common hj hk hx hy ne e)
  have yx : ¬ R y x := by
    rw [inter_comm] at many
    exact fun e => (not_lt_of_ge many) (h.few_common hk hj hy hx (Ne.symm ne) e)
  have eqj := eq_of_subset_of_card_le (h.common_sub hj hk hx hy ne yx)
    ((p.part J hj).2.2.2.2.le.trans many)
  rw [inter_comm] at many eqj
  have eqk := eq_of_subset_of_card_le (h.common_sub hk hj hy hx (Ne.symm ne) xy)
    ((p.part K hk).2.2.2.2.le.trans many)
  have eq := eqj.symm.trans eqk
  have hit : y ∈ reach R V (bd R V J) := by
    by_contra miss
    have outside : y ∈ (V \ J) \ reach R V (bd R V J) :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(p.part K hk).1 hy,
        fun yj => disjoint_left.mp (p.disj J hj K hk ne) yj hy⟩,miss⟩
    rw [← h.predecessors hj hx] at outside
    exact yx (mem_filter.mp (mem_sdiff.mp outside).1).2
  rw [eq] at hit
  rcases (mem_filter.mp hit).2 with b | ⟨z,zs,zy⟩
  · exact (mem_sdiff.mp b).2 hy
  exact h.o y ((p.part K hk).1 hy) z ((mem_filter.mp (mem_sdiff.mp zs).1).1)
    (h.sends hk hy zs) zy

theorem preserve (e : Equiv.Perm α) (ev : ∀ x, e x ∈ V ↔ x ∈ V)
    (er : ∀ u ∈ V, ∀ v ∈ V, R (e u) (e v) ↔ R u v)
    (hj : J ∈ p.parts) (hk : K ∈ p.parts) (hx : x ∈ J) (hy : e x ∈ K) :
    J.image e = K := by
  have out_eq {u : α} (hu : u ∈ V) : (out R V u).image e = out R V (e u) := by
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    have me : e v ∈ (out R V u).image e ↔ v ∈ out R V u := by simp
    rw [me, out, out, mem_filter, mem_filter, ev]
    exact and_congr_right fun hv => (er u hu v hv).symm
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have js := (p.part J hj).1
    obtain ⟨L,hl,hwL⟩ := p.cover (e w) ((ev w).mpr (js hw))
    have same : K = L := by
      apply (h.recognize hk hl hy hwL).mpr
      rw [← out_eq (js hx), ← out_eq (js hw), ← image_inter _ _ e.injective,
        card_image_of_injective _ e.injective]
      exact (h.recognize hj hj hx hw).mp rfl
    exact same.symm ▸ hwL
  rw [card_image_of_injective _ e.injective,(p.part J hj).2.1,(p.part K hk).2.1]

/-- The quotient inherits the transitive action of the original graph. -/
theorem quotient_vt (t : VT R V) : VT (blockEdge R) p.parts := by
  intro A ha B hb
  have ne (L : Finset α) (hl : L ∈ p.parts) : L.Nonempty :=
    card_pos.mp (by rw [(p.part L hl).2.1]; exact p.hp)
  obtain ⟨a,aa⟩ := ne A ha
  obtain ⟨b,bb⟩ := ne B hb
  obtain ⟨e,rfl,ev,er⟩ := t a ((p.part A ha).1 aa) b ((p.part B hb).1 bb)
  let E : Equiv.Perm (Finset α) :=
    { toFun := fun L => L.image e
      invFun := fun L => L.image e.symm
      left_inv := fun L => by simp [image_image]
      right_inv := fun L => by simp [image_image] }
  have closed (L : Finset α) (hl : L ∈ p.parts) : E L ∈ p.parts := by
    obtain ⟨w,hw⟩ := ne L hl
    obtain ⟨K,hk,wk⟩ := p.cover (e w) ((ev w).mpr ((p.part L hl).1 hw))
    change L.image e ∈ p.parts
    rwa [h.preserve e ev er hl hk hw wk]
  have eq : p.parts.image E = p.parts :=
    eq_of_subset_of_card_le (image_subset_iff.mpr closed)
      (by rw [card_image_of_injective _ E.injective])
  refine ⟨E, h.preserve e ev er ha hb aa bb, ?_, ?_⟩
  · intro L
    have claim : E L ∈ p.parts.image E ↔ L ∈ p.parts := by simp
    rwa [eq] at claim
  intro L hl M hm
  change blockEdge R (L.image e) (M.image e) ↔ blockEdge R L M
  constructor
  · rintro ⟨neq,u,hu,v,hv,uv⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact ⟨fun same => neq (congrArg E same),x,hx,y,hy,
      (er x ((p.part L hl).1 hx) y ((p.part M hm).1 hy)).mp uv⟩
  · rintro ⟨neq,x,hx,y,hy,xy⟩
    exact ⟨fun same => neq (E.injective same),e x,mem_image_of_mem e hx,
      e y,mem_image_of_mem e hy,(er x ((p.part L hl).1 hx) y ((p.part M hm).1 hy)).mpr xy⟩

end Blocks.Tight
end CH

#print axioms CH.Blocks.Tight.recognize
#print axioms CH.Blocks.Tight.quotient_vt
