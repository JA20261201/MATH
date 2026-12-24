import CHBase

/-!
# A separated triple in the seven-vertex quotient

Each endpoint of an edge has four neighbors after directions are
forgotten. A common neighbor gives a transitive triangle. Transitivity
then puts an edge inside every out-neighborhood.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X B C : Finset α}

private theorem linked_pair (o : Oriented R X) (f : Free R X)
    (tx : VT R X) (gx : Reg R X 2) (size : X.card = 7) (v : α) (hv : v ∈ X) :
    ∃ d ∈ out R X v, ∃ e ∈ out R X v, R d e := by
  by_contra! no
  have never (a : α) (ha : a ∈ X) (b : α) (hb : b ∈ X) (c : α) (hc : c ∈ X)
      (ab : R a b) (ac : R a c) (bc : R b c) : False := by
    obtain ⟨p,pv,px,pr⟩ := tx a ha v hv
    subst v
    exact no (p b) (mem_filter.mpr ⟨(px b).mpr hb,(pr a ha b hb).mpr ab⟩)
      (p c) (mem_filter.mpr ⟨(px c).mpr hc,(pr a ha c hc).mpr ac⟩) ((pr b hb c hc).mpr bc)
  let N := fun a => out R X a ∪ out (flip R) X a
  have sub (a : α) : N a ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have count (a : α) (ha : a ∈ X) : (N a).card = 4 := by
    have dis : Disjoint (out R X a) (out (flip R) X a) := by
      refine disjoint_left.mpr fun b hb h => ?_
      exact o a ha b (mem_filter.mp hb).1 (mem_filter.mp hb).2 (mem_filter.mp h).2
    unfold N
    rw [card_union_of_disjoint dis,(gx a ha).1,(gx a ha).2]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (out R X v).card by rw [(gx v hv).1]; decide)
  obtain ⟨wx,vw⟩ := mem_filter.mp hw
  have dis : Disjoint (N v) (N w) := by
    refine disjoint_left.mpr fun u vu wu => ?_
    have ux := sub v vu
    rcases mem_union.mp vu with h|h <;> rcases mem_union.mp wu with g|g
    · exact never v hv w wx u ux vw (mem_filter.mp h).2 (mem_filter.mp g).2
    · exact never v hv u ux w wx (mem_filter.mp h).2 vw (mem_filter.mp g).2
    · exact f v hv w wx u ux vw (mem_filter.mp g).2 (mem_filter.mp h).2
    · exact never u ux v hv w wx (mem_filter.mp h).2 (mem_filter.mp g).2 vw
  have h := card_le_card (union_subset (sub v) (sub w))
  rw [card_union_of_disjoint dis,count v hv,count w wx,size] at h
  omega

private theorem sink_three (o : Oriented R X) (f : Free R X) (bs : B ⊆ X)
    (hb : B.card = 3) : ∃ v ∈ B, ∀ b ∈ B, ¬ R v b := by
  by_contra! all
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨b,hb',ab⟩ := all a ha
  obtain ⟨c,hc,bc⟩ := all b hb'
  obtain ⟨d,hd,cd⟩ := all c hc
  have ne {x y : α} (hx : x ∈ B) (xy : R x y) : x ≠ y := by
    rintro rfl
    exact o x (bs hx) x (bs hx) xy xy
  have ac : a ≠ c := fun e => o a (bs ha) b (bs hb') ab (e.symm ▸ bc)
  have bd : b ≠ d := fun e => o b (bs hb') c (bs hc) bc (e.symm ▸ cd)
  have ad : a ≠ d := fun e => f a (bs ha) b (bs hb') c (bs hc) ab bc (e.symm ▸ cd)
  have h := card_le_card (show {a,b,c,d} ⊆ B from
    insert_subset ha (insert_subset hb' (insert_subset hc (singleton_subset_iff.mpr hd))))
  simp [ne ha ab,ne hb' bc,ne hc cd,ac,bd,ad,hb] at h

/-- A three-element side avoiding a pair contains a vertex together
with both its out-neighbors. -/
theorem seven_triple (o : Oriented R X) (f : Free R X) (tx : VT R X) (gx : Reg R X 2)
    (size : X.card = 7) (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C)
    (hb : B.card = 3) (hc : C.card = 2) : ∃ v ∈ B, out R X v ⊆ B := by
  obtain ⟨v,hv,sink⟩ := sink_three o f bs hb
  obtain ⟨d,hd,e,he,de⟩ := linked_pair o f tx gx size v (bs hv)
  obtain ⟨dx,vd⟩ := mem_filter.mp hd
  obtain ⟨ex,ve⟩ := mem_filter.mp he
  have dn : d ∉ B := fun h => sink d h vd
  have ne : d ≠ e := by rintro rfl; exact o d dx d dx de de
  have nd : v ≠ d := fun h => dn (h ▸ hv)
  have ext (a : α) (ha : a ∈ B) (b : α) (hb' : b ∈ out R X a) (no : b ∉ B) :
      b ∈ X \ (B ∪ C) := by
    obtain ⟨bx,ab⟩ := mem_filter.mp hb'
    exact mem_sdiff.mpr ⟨bx,fun hit =>
      gap.2 a ha b ((mem_union.mp hit).resolve_left no) ab⟩
  have rem : {d,e} = X \ (B ∪ C) := by
    refine eq_of_subset_of_card_le (insert_subset (ext v hv d hd dn)
      (singleton_subset_iff.mpr (ext v hv e he (fun h => sink e h ve)))) ?_
    rw [card_sdiff_of_subset (union_subset bs cs),card_union_of_disjoint gap.1,size,hb,hc]
    simp [ne]
  have inc : {v,d} = out (flip R) X e := by
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨bs hv,ve⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨dx,de⟩))) ?_
    rw [(gx e ex).2]
    simp [nd]
  by_contra! bad
  have sub : B ⊆ out (flip R) X d := by
    intro a ha
    refine mem_filter.mpr ⟨bs ha,?_⟩
    obtain ⟨b,hb',no⟩ := not_subset.mp (bad a ha)
    have hit := ext a ha b hb' no
    rw [← rem,mem_insert,mem_singleton] at hit
    rcases hit with rfl|rfl
    · exact (mem_filter.mp hb').2
    have ae : a ∈ out (flip R) X b := mem_filter.mpr ⟨bs ha,(mem_filter.mp hb').2⟩
    rw [← inc,mem_insert,mem_singleton] at ae
    rcases ae with rfl|rfl
    · exact vd
    exact (dn ha).elim
  have count := card_le_card sub
  rw [hb,(gx d dx).2] at count
  omega

#print axioms seven_triple
end CH
