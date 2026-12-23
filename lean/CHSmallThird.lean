import CHSingleArithmetic
import CHSingleCount
import CHInCap

/-!
# Two arbitrary transitive interiors with an additional small part

In particular the singleton case allows every order and every internal
degree in the first two parts. The additional part can be arbitrary,
including arcs between its own vertices.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH
variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s q : ℕ}

private theorem count_strict
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (deg : MinThird R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) (gy : Reg R Y s)
    (small : Z.card ≤ 3) (pos : 0 < Z.card) (size : 3 < (X ∪ Y ∪ Z).card ∨ Z.card < 3) :
    2*(X.card*(q-r)+Y.card*q) <
      2*(Y.card*Remainder.allowance X.card r s q Z.card)+Z.card*(X.card+Y.card) := by
  have lo := single_count xy rest o f d tx gx (fun y hy => (gy y hy).1.le) Remainder.cap
  have tot : (X ∪ Y ∪ Z).card = X.card+Y.card+Z.card := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy]
  have upper (z : α) (hz : z ∈ Z) :
      2 * (out (flip R) (X ∪ Y ∪ Z) z).card < X.card+Y.card := by
    have hv := mem_union_right (X ∪ Y) hz
    have cap := indegree_half o f deg hv
    rcases size with h|h
    · have := indegree_strict o f deg h hv
      omega
    omega
  have high := sum_lt_sum_of_nonempty (card_pos.mp pos) upper
  simp only [two_mul, sum_add_distrib, sum_const_nat (fun _ _ => rfl)] at high
  omega

/-- The two transitive parts may have unrelated orders and degrees. -/
theorem triangle_small_third
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (third : ((X ∪ Y ∪ Z).card+2)/3 = q)
    (range : Remainder.Range X.card Y.card r s q Z.card) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have xs : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have ys : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have hr := vt_bound nx (o.sub xs) (f.sub xs) tx gx
  have hs := vt_bound ny (o.sub ys) (f.sub ys) ty gy
  have total : (X ∪ Y ∪ Z).card = X.card+Y.card+Z.card := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy]
  have size := range
  unfold Remainder.Range at size
  have d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have le : Z.card ≤ 3 := by omega
  have pos : 0 < Z.card := by omega
  have strict : 3 < (X ∪ Y ∪ Z).card ∨ Z.card < 3 := by omega
  have e : X.card+Y.card+Z.card ≤ 3*q := by omega
  have a := count_strict xy rest o f deg d tx gx gy le pos strict
  rw [union_comm X Y] at rest o f deg d strict
  have b := count_strict xy.symm rest o f deg d ty gy gx le pos strict
  rw [Nat.add_comm Y.card X.card] at b
  rcases le_total Y.card X.card with ord|ord
  · rcases Remainder.compare ord hr hs e range with p|p
    · exact a.not_ge p
    · exact b.not_ge p
  rw [Nat.add_comm X.card Y.card] at e a b
  rcases Remainder.compare ord hs hr e range.swap with p|p
  · exact b.not_ge p
  · exact a.not_ge p

/-- All cross arcs are arbitrary, with no expansion or degree hypothesis. -/
theorem triangle_singleton_all {z : α}
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) {z})
    (nx : X.Nonempty) (ny : Y.Nonempty)
    (o : Oriented R (X ∪ Y ∪ {z})) (deg : MinThird R (X ∪ Y ∪ {z}))
    (tx : VT R X) (ty : VT R Y) : ¬ Free R (X ∪ Y ∪ {z}) := by
  obtain ⟨_,gx⟩ := tx.reg
  obtain ⟨_,gy⟩ := ty.reg
  exact triangle_small_third xy rest nx ny o deg tx ty gx gy rfl (.inl (card_singleton z))

/-- Even the arc between the two additional vertices is unrestricted. -/
theorem triangle_two_extra_all
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (sz : Z.card = 2)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) : ¬ Free R (X ∪ Y ∪ Z) := by
  obtain ⟨_,gx⟩ := tx.reg
  obtain ⟨_,gy⟩ := ty.reg
  exact triangle_small_third xy rest nx ny o deg tx ty gx gy rfl (.inr (.inl sz))

end CH
#print axioms CH.triangle_small_third
#print axioms CH.triangle_singleton_all
#print axioms CH.triangle_two_extra_all
