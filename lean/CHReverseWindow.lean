import CHCycle
import CHWitnessCount
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting incoming edges through a four-cycle in the first part

The vertices of the second part sending to `z` have few predecessors
in two consecutive blocks reached almost completely by `z`. Their
outgoing edges then concentrate in the first of these two blocks.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder
variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V J₀ J₁ J₂ J₃ : Finset α} {r s a h : ℕ} {x z : α}

namespace Cycle

private theorem count_split (w : Cycle R Y J₀ J₁ J₂ J₃ a h) (T : α → α → Prop) (v : α) :
    (out T Y v).card = (out T J₀ v).card + (out T J₁ v).card +
      ((out T J₂ v).card + (out T J₃ v).card) := by
  unfold out
  rw [← w.cover, filter_union, card_union_of_disjoint (disjoint_filter_filter w.ds),
    filter_union, card_union_of_disjoint (disjoint_filter_filter w.d01),
    filter_union, card_union_of_disjoint (disjoint_filter_filter w.d23)]

omit [DecidableEq α] in
private theorem no_triangle_pair {A B : Finset α} (f : Free R V) (hx : x ∈ V)
    (av : A ⊆ V) (bv : B ⊆ V) (e : ∀ u ∈ A, ∀ v ∈ B, R u v) :
    (out R A x).card = 0 ∨ (out (flip R) B x).card = 0 := by
  by_contra! bad
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero bad.1)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero bad.2)
  obtain ⟨ua,xu⟩ := mem_filter.mp hu
  obtain ⟨vb,vx⟩ := mem_filter.mp hv
  exact f x hx u (av ua) v (bv vb) xu (e u ua v vb) vx

/-- The incoming degree deficit pays for at most four missing edges
to the target block per unit. An exceptional vertex must send to the entire target block. -/
theorem reverse_local (w : Cycle R X J₀ J₁ J₂ J₃ a h) (rx : r = h+a)
    (o : Oriented R V) (f : Free R V) (xv : X ⊆ V) (hx : x ∈ V) (hz : z ∈ V)
    (xz : R x z) (ps : r ≤ (out R X x).card + 1)
    (miss : 7*((J₂ ∪ J₃) \ out R X z).card < h) :
    h ≤ (out R J₂ x).card + 4 + 4*(r+1-2-(out (flip R) X x).card) ∧
    (r+3 ≤ (out (flip R) X x).card → h ≤ (out R J₂ x).card) := by
  have j01 : J₀ ∪ J₁ ⊆ V := by apply Subset.trans _ xv; rw [← w.cover]; exact subset_union_left
  have j23 : J₂ ∪ J₃ ⊆ V := by apply Subset.trans _ xv; rw [← w.cover]; exact subset_union_right
  have j0 : J₀ ⊆ V := subset_union_left.trans j01
  have j1 : J₁ ⊆ V := subset_union_right.trans j01
  have j2 : J₂ ⊆ V := subset_union_left.trans j23
  have j3 : J₃ ⊆ V := subset_union_right.trans j23
  have sub : out (flip R) (J₂ ∪ J₃) x ⊆ (J₂ ∪ J₃) \ out R X z := by
    intro u hu
    obtain ⟨um,ux⟩ := mem_filter.mp hu
    exact mem_sdiff.mpr ⟨um, fun zu => f x hx z hz u (j23 um) xz (mem_filter.mp zu).2 ux⟩
  have small := (Nat.mul_le_mul_left 7 (card_le_card sub)).trans_lt miss
  have eq : (out (flip R) (J₂ ∪ J₃) x).card =
      (out (flip R) J₂ x).card + (out (flip R) J₃ x).card := by
    unfold out
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter w.d23)]
  rw [eq] at small
  have p := w.count_split R x
  have q := w.count_split (flip R) x
  have cap {J : Finset α} (jv : J ⊆ V) (sz : J.card = h) :
      (out R J x).card + (out (flip R) J x).card ≤ h := by
    have := (gap_card (show out R J x ⊆ J from filter_subset _ _)
      (show out (flip R) J x ⊆ J from filter_subset _ _) (vertex_gap o f jv hx)).trans_eq sz
    omega
  have cap0 := cap j0 w.sz0
  have cap1 := cap j1 w.sz1
  have cap2 := cap j2 w.sz2
  have cap3 := cap j3 w.sz3
  have e01 := no_triangle_pair f hx j0 j1 w.e01
  have e12 := no_triangle_pair f hx j1 j2 w.e12
  have e23 := no_triangle_pair f hx j2 j3 w.e23
  have e30 := no_triangle_pair f hx j3 j0 w.e30
  have := w.form
  have := w.sz1
  have cut := (cut_profile o f j1 w.tr1 w.reg1 hx).2
  omega

/-- Only the vertices in block two missed by `z` can receive more than
`s + 2` edges from the second part. Keep this correction explicit. -/
theorem reverse_count (w : Cycle R X J₀ J₁ J₂ J₃ a h) (rx : r = h+a)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sy : Y.card = 3*s+2) (tz : Z.card = 3) (hz : z ∈ Z)
    (miss : 7*((J₂ ∪ J₃) \ out R X z).card < h) :
    h*(out (flip R) Y z).card ≤ h*(s+2) + 2*(J₂ \ out R X z).card +
      4*(out (flip R) Y z).card + 4*loss R X Y r 1 := by
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have j2 : J₂ ⊆ X := by rw [← w.cover]; exact subset_union_left.trans subset_union_right
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) :
      r+s+2 ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
    have h := d v hv
    unfold out at h
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h
  have lo (v : α) (hv : v ∈ out (flip R) Y z) :
      h ≤ (out R J₂ v).card + 4 + 4*(r+1-2-(out (flip R) X v).card) := by
    obtain ⟨hv,vz⟩ := mem_filter.mp hv
    have : (out R Z v).card ≤ Z.card := card_le_card (filter_subset _ _)
    have := split v (yv hv)
    have := (gy v hv).1
    exact (w.reverse_local rx o f xv (yv hv) (zv hz) vz (by omega) miss).1
  have hi (x : α) (hx : x ∈ J₂) :
      (out (flip R) (out (flip R) Y z) x).card ≤
        s+2 + 2*(if x ∉ out R X z then 1 else 0) := by
    have := split x (xv (j2 hx))
    have := (gx x (j2 hx)).1
    have := (cut_profile o f yv ty gy (xv (j2 hx))).2
    have sub : out (flip R) (out (flip R) Y z) x ⊆ out (flip R) Y x :=
      filter_subset_filter _ (filter_subset _ _)
    have := card_le_card sub
    by_cases zx : x ∈ out R X z
    · have fewer : (out R Z x).card < Z.card := by
        apply card_lt_card
        refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z,hz,fun e => ?_⟩
        exact o z (zv hz) x (xv (j2 hx)) (mem_filter.mp zx).2 (mem_filter.mp e).2
      rw [ite_eq_right (not_not.mpr zx)]
      omega
    have : (out R Z x).card ≤ Z.card := card_le_card (filter_subset _ _)
    rw [ite_eq_left zx]
    omega
  have l := sum_le_sum lo
  have u := sum_le_sum hi
  have cross : (∑ v ∈ out (flip R) Y z, (out R J₂ v).card) =
      ∑ x ∈ J₂, (out (flip R) (out (flip R) Y z) x).card :=
    double_count (out (flip R) Y z) J₂ R
  have sub : (∑ v ∈ out (flip R) Y z, (r+1-2-(out (flip R) X v).card)) ≤ loss R X Y r 1 :=
    sum_le_sum_of_subset (show out (flip R) Y z ⊆ Y from filter_subset _ _)
  have eq : (J₂ \ out R X z).card = ∑ x ∈ J₂, (if x ∉ out R X z then 1 else 0) := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext
    simp
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib, sum_add_distrib, ← mul_sum, cross,
    sum_const_nat (fun _ _ => rfl), Nat.mul_comm _ h, Nat.mul_comm _ 4] at l
  rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), ← mul_sum, ← eq, w.sz2] at u
  omega

/-- Uniform incoming edge bound when two consecutive blocks are almost
entirely reached. -/
theorem reverse_bound (w : Cycle R X J₀ J₁ J₂ J₃ a h) (rx : r = h+a)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sy : Y.card = 3*s+2) (tz : Z.card = 3) (hz : z ∈ Z)
    (miss : 7*((J₂ ∪ J₃) \ out R X z).card < h) :
    h*(out (flip R) Y z).card ≤ h*(s+3) + 4*(out (flip R) Y z).card + 4*loss R X Y r 1 := by
  have bound := w.reverse_count rx xy rest o f d ty gx gy sy tz hz miss
  have sub : J₂ \ out R X z ⊆ (J₂ ∪ J₃) \ out R X z := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  have := card_le_card sub
  rw [Nat.mul_succ h (s+2)]
  omega

/-- The required coverage follows from concentration on two consecutive
blocks and reaching more than thirteen twenty-eighths of the first part. -/
theorem reverse_concentrated (w : Cycle R X J₀ J₁ J₂ J₃ a h) (rx : r = h+a)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sy : Y.card = 3*s+2) (tz : Z.card = 3) (hz : z ∈ Z)
    (sub : out R X z ⊆ J₂ ∪ J₃) (big : 13*X.card < 28*(out R X z).card) :
    h*(out (flip R) Y z).card ≤ h*(s+3) + 4*(out (flip R) Y z).card + 4*loss R X Y r 1 := by
  apply w.reverse_bound rx xy rest o f d ty gx gy sy tz hz
  have size := w.card
  rw [card_sdiff_of_subset sub, card_union_of_disjoint w.d23, w.sz2, w.sz3]
  have := w.form
  omega

/-- All witnesses have a common successor in the first part reached by z. -/
theorem witness_cap (w : Cycle R X J₀ J₁ J₂ J₃ a h) (rx : r = h+a)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sy : Y.card = 3*s+2) (tz : Z.card = 3) (hz : z ∈ Z)
    (miss : 7*((J₂ ∪ J₃) \ out R X z).card < h) :
    (witnesses R X Y Z r 1).card ≤ s+2 := by
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have j2 : J₂ ⊆ X := by rw [← w.cover]; exact subset_union_left.trans subset_union_right
  obtain ⟨u,hj,hu⟩ : ∃ u ∈ J₂, u ∈ out R X z := by
    by_contra! bad
    have inc : J₂ ⊆ (J₂ ∪ J₃) \ out R X z :=
      fun v hv => mem_sdiff.mpr ⟨mem_union_left _ hv,bad v hv⟩
    have := card_le_card inc
    have := w.sz2
    omega
  have sub : witnesses R X Y Z r 1 ⊆ out (flip R) Y u := by
    intro v hv
    obtain ⟨vy,_,b,c⟩ := mem_filter.mp hv
    have vz := (mem_filter.mp (witness_subset tz hz hv)).2
    have low := (w.reverse_local rx o f xv (yv vy) (zv hz) vz (by omega) miss).2 (by omega)
    have full : out R J₂ v = J₂ := eq_of_subset_of_card_le (filter_subset _ _)
      (by rw [w.sz2]; exact low)
    exact mem_filter.mpr ⟨vy,(mem_filter.mp (show u ∈ out R J₂ v by rwa [full])).2⟩
  have fewer : (out R Z u).card < Z.card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z,hz,fun e => ?_⟩
    exact o z (zv hz) u (xv (j2 hj)) (mem_filter.mp hu).2 (mem_filter.mp e).2
  have total := d u (xv (j2 hj))
  unfold out at total
  rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
    filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at total
  change r+s+2 ≤ (out R X u).card+(out R Y u).card+(out R Z u).card at total
  have := (gx u (j2 hj)).1
  have := (cut_profile o f yv ty gy (xv (j2 hj))).2
  have := card_le_card sub
  omega

end Cycle
end CH.Remainder

#print axioms CH.Remainder.Cycle.reverse_local
#print axioms CH.Remainder.Cycle.reverse_count
#print axioms CH.Remainder.Cycle.reverse_bound
#print axioms CH.Remainder.Cycle.reverse_concentrated
#print axioms CH.Remainder.Cycle.witness_cap
