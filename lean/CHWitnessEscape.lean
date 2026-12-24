import CHBothQuotients

/-!
# A common successor of a witness and an extra vertex

The witness and the extra vertex have a common successor in the first
part by counting. Its successors in the second part avoid all the
predecessors of both vertices.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z J : Finset α} {r s : ℕ} {z w : α}

theorem witness_escape (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (gx : Reg R X r) (sx : X.card = 3*r+1) (tz : Z.card = 3) (hz : z ∈ Z)
    (many : r ≤ (out R X z).card) (hw : w ∈ witnesses R X Y Z r 1)
    (js : J ⊆ Y) (avoid : Disjoint J (out (flip R) Y z))
    (edges : ∀ t ∈ J, R t w) :
    s+J.card+(out (flip R) Y z).card ≤ Y.card := by
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : z ∈ X ∪ Y ∪ Z := mem_union_right _ hz
  have wz : R w z := (mem_filter.mp (witness_subset tz hz hw)).2
  obtain ⟨wy,_,wo,wi⟩ := mem_filter.mp hw
  have wv := yv wy
  have hit : (out R X w ∩ out R X z).Nonempty := by
    by_contra no
    have sep : Disjoint (out R X w) (out R X z) :=
      disjoint_left.mpr fun v vw vz => no ⟨v,mem_inter.mpr ⟨vw,vz⟩⟩
    have blocked : Disjoint (out R X z) (out (flip R) X w) := by
      refine disjoint_left.mpr fun v vz vw => ?_
      obtain ⟨vx,zv'⟩ := mem_filter.mp vz
      exact f w wv z zv v (xv vx) wz zv' (mem_filter.mp vw).2
    have sep' := disjoint_union_left.mpr ⟨(vertex_gap o f xv wv).1,blocked⟩
    have sub : out R X w ∪ out R X z ∪ out (flip R) X w ⊆ X :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
    have bound := card_le_card sub
    rw [card_union_of_disjoint sep',card_union_of_disjoint sep] at bound
    omega
  obtain ⟨v,hv⟩ := hit
  obtain ⟨vw,vz⟩ := mem_inter.mp hv
  obtain ⟨vx,wv'⟩ := mem_filter.mp vw
  have zv' := (mem_filter.mp vz).2
  have two : (out R Z v).card < Z.card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨z,hz,fun vz => o z zv v (xv vx) zv' (mem_filter.mp vz).2⟩
  have lower : s ≤ (out R Y v).card := by
    have h := d v (xv vx)
    unfold out at h
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at h
    have := (gx v vx).1
    unfold out at this two ⊢
    omega
  have away : Disjoint (out R Y v) J := by
    refine disjoint_left.mpr fun t ht tj => ?_
    exact f w wv v (xv vx) t (yv (js tj)) wv' (mem_filter.mp ht).2 (edges t tj)
  have miss : Disjoint (out R Y v) (out (flip R) Y z) := by
    refine disjoint_left.mpr fun t ht tz' => ?_
    obtain ⟨ty,vt⟩ := mem_filter.mp ht
    exact f z zv v (xv vx) t (yv ty) zv' vt (mem_filter.mp tz').2
  have sub : out R Y v ∪ J ∪ out (flip R) Y z ⊆ Y :=
    union_subset (union_subset (filter_subset _ _) js) (filter_subset _ _)
  have bound := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨miss,avoid⟩),
    card_union_of_disjoint away] at bound
  omega

#print axioms witness_escape
end CH.Remainder
