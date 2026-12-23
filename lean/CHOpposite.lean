import CHParts

/-!
# Opposite concentrations of incoming edges

Two vertices missing each other's parts must have a common out-neighbor in
the third part. If they each receive too many arcs from the other's part,
that common neighbor cannot meet the minimum outdegree.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {r m : ℕ}

private lemma degree_upper (cover : X ∪ Y ∪ Z = V) (d : MinThird R V)
    (total : V.card = 3*m) {u : α} (hu : u ∈ V) :
    m ≤ (out R X u).card + (out R Y u).card + (out R Z u).card := by
  have a := d u hu
  rw [total] at a
  have eq : out R V u = out R X u ∪ out R Y u ∪ out R Z u := by
    unfold out
    rw [← cover, filter_union, filter_union]
  rw [eq] at a
  have b := card_union_le (out R X u) (out R Y u)
  have c := card_union_le (out R X u ∪ out R Y u) (out R Z u)
  omega

private lemma avoid_incoming (s : X ⊆ V) (size : X.card = m) (f : Free R V)
    {v z : α} (hv : v ∈ V) (hz : z ∈ V) (e : R v z)
    (c : m-r ≤ (out (flip R) X v).card) : (out R X z).card ≤ r := by
  have di : Disjoint (out R X z) (out (flip R) X v) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    exact f v hv z hz x (s hx) e ex (mem_filter.mp hx').2
  have b : (out R X z ∪ out (flip R) X v).card ≤ X.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint di] at b
  omega

/-- Opposite concentrations in two equal parts are impossible. -/
theorem no_opposite (cover : X ∪ Y ∪ Z = V) (sx : X.card = m) (sy : Y.card = m)
    (sz : Z.card = m) (large : 3*r < m) (o : Oriented R V) (f : Free R V)
    (d : MinThird R V) (total : V.card = 3*m) (rx : Reg R X r) (ry : Reg R Y r)
    (rz : Reg R Z r) {v w : α} (vx : v ∈ X) (wy : w ∈ Y)
    (cv : m-r ≤ (out (flip R) Y v).card) (cw : m-r ≤ (out (flip R) X w).card)
    (bv : (out R Y v).card = 0) (bw : (out R X w).card = 0) : False := by
  have xs : X ⊆ V := (subset_union_left.trans subset_union_left).trans cover.subset
  have ys : Y ⊆ V := (subset_union_right.trans subset_union_left).trans cover.subset
  have zs : Z ⊆ V := subset_union_right.trans cover.subset
  have a := degree_upper cover d total (xs vx)
  have b := degree_upper cover d total (ys wy)
  rw [(rx v vx).1, bv] at a
  rw [(ry w wy).1, bw] at b
  have bound : (out R Z v ∪ out R Z w).card ≤ Z.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have count := card_union_add_card_inter (out R Z v) (out R Z w)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (out R Z v ∩ out R Z w).card by omega)
  obtain ⟨hv,hw⟩ := mem_inter.mp hz
  obtain ⟨zz,ev⟩ := mem_filter.mp hv
  by_cases eq : z = v
  · subst z
    exact o v (xs vx) v (xs vx) ev ev
  have limY := avoid_incoming ys sy f (xs vx) (zs zz) ev cv
  have limX := avoid_incoming xs sx f (ys wy) (zs zz) (mem_filter.mp hw).2 cw
  have low := degree_upper cover d total (zs zz)
  rw [(rz z zz).1] at low
  omega

end CH

#print axioms CH.no_opposite
