import CHWitnessCount
import CHJointArithmetic
import CHRatio

/-!
# Simultaneous bounds for the cuts at the three extra vertices

Use the common set of witnesses to charge all three cuts. A density
bound in each interior limits the number of arcs into the extra set.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s M N : ℕ}

def contact (R : α → α → Prop) (X Z : Finset α) (M : ℕ) : Prop :=
  ∀ z ∈ Z, 0 < (out R X z).card → 0 < (out (flip R) X z).card →
    16*((out R X z).card+(out (flip R) X z).card) ≤ M

theorem extra_pair {V : Finset α} (zs : Z ⊆ V)
    (o : Oriented R V) (tz : Z.card = 3) (z : α) (hz : z ∈ Z) :
      (out R Z z).card + (out (flip R) Z z).card ≤ 2 := by
    have di : Disjoint (out R Z z) (out (flip R) Z z) := by
      refine disjoint_left.mpr fun w h h' => ?_
      obtain ⟨hw,edge⟩ := mem_filter.mp h
      exact o z (zs hz) w (zs hw) edge (mem_filter.mp h').2
    have miss : z ∉ out R Z z ∪ out (flip R) Z z := by
      intro h
      have zz : R z z := (mem_union.mp h).elim
        (fun e => (mem_filter.mp e).2) (fun e => (mem_filter.mp e).2)
      exact o z (zs hz) z (zs hz) zz zz
    have h : (insert z (out R Z z ∪ out (flip R) Z z)).card ≤ Z.card :=
      card_le_card (insert_subset hz (union_subset (filter_subset _ _) (filter_subset _ _)))
    rw [card_insert_of_notMem miss,card_union_of_disjoint di,tz] at h
    omega

theorem contact_sum (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) (large : 63 ≤ X.card+Y.card)
    (mx : 16*(2*r+1) ≤ M) (ny : 16*(2*s+2) ≤ N)
    (ex : contact R X Z M) (ey : contact R Y Z N) :
    16*(fromPart R X Z + fromPart R Y Z + (X.card+Y.card)) ≤ 3*(M+N) := by
  have ratio := ratio_bound xy rest o deg tx ty gx gy sx sy tz f
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) :
      r+s+2 ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
    have h := d v hv
    unfold out at h
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h

  have point (z : α) (hz : z ∈ Z) :
      48*((out (flip R) X z).card+(out (flip R) Y z).card)+24*(out (flip R) Z z).card+
        16*(X.card+Y.card) ≤ 3*(M+N)+24*(out R Z z).card := by
    have bx := cut_profile o f xv tx gx (zs hz)
    have by' := cut_profile o f yv ty gy (zs hz)
    have mix := two_traffic xy rest o f d ty gx gy sy (by omega) tz hz
    have rev : s*(out R X z).card ≤ (Y.card - (out (flip R) Y z).card)*(r+1) := by
      rw [union_comm X Y] at rest o f d
      rw [Nat.add_comm r s] at d
      exact two_traffic xy.symm rest o f d tx gy gx sx (by omega) tz hz
    apply joint_point sx sy (by omega) (by omega) (by omega) (extra_pair zs o tz z hz)
      (split z (zs hz)) bx.1 by'.1 _ _ (ex z hz) (ey z hz) mix rev mx ny
    · intro hd
      have := pair_cap xv yv zs o f d rfl tz gy hz hd
      omega
    · intro hb
      have := pair_cap yv xv zs o f d (by rw [union_comm Y X]) tz gx hz hb
      omega
  have ub := sum_le_sum point
  simp only [sum_add_distrib, ← mul_sum, sum_const_nat (fun _ _ => rfl),tz] at ub
  have : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
    double_count Z Z R
  unfold fromPart
  omega

theorem joint_quarter (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) (large : 63 ≤ X.card+Y.card) :
    4*(fromPart R X Z + fromPart R Y Z) ≤ 5*(X.card+Y.card) := by
  have := ratio_bound xy rest o deg tx ty gx gy sx sy tz f
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have ex : contact R X Z (12*X.card) := by
    intro z hz b c
    have := quarter_profile o f xv tx gx (zs hz) (by omega) b c
    omega
  have ey : contact R Y Z (12*Y.card) := by
    intro z hz b c
    have := quarter_profile o f yv ty gy (zs hz) (by omega) b c
    omega
  have := contact_sum xy rest o deg tx ty gx gy sx sy tz f large (by omega) (by omega) ex ey
  omega

theorem both_counts (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) :
    let T := fromPart R X Z + fromPart R Y Z
    4*(X.card+Y.card) + 3*loss R X Y r 1 ≤ 3*(T+(witnesses R X Y Z r 1).card) ∧
    2*X.card+5*Y.card + 3*loss R Y X s 2 ≤ 3*(T+(witnesses R Y X Z s 2).card) := by
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have a := witness_count xy rest o f d tx gx gy sx (by omega) tz (by decide) (by decide)
  rw [union_comm X Y] at rest o f d
  rw [Nat.add_comm r s] at d
  have b := witness_count xy.symm rest o f d ty gy gx sy (by omega) tz (by decide) (by decide)
  dsimp only
  exact ⟨a,by rw [Nat.add_comm (fromPart R X Z)]; exact b⟩

/-- Linear lower bounds, with the loss terms retained. -/
theorem many_witnesses (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) (large : 63 ≤ X.card+Y.card) :
    X.card+Y.card+12*loss R X Y r 1 ≤ 12*(witnesses R X Y Z r 1).card ∧
    5*Y.card+12*loss R Y X s 2 ≤ 7*X.card+12*(witnesses R Y X Z s 2).card := by
  have := joint_quarter xy rest o deg tx ty gx gy sx sy tz f large
  obtain ⟨h,g⟩ := both_counts xy rest o deg tx ty gx gy sx sy tz f
  omega

end CH.Remainder

#print axioms CH.Remainder.contact_sum
#print axioms CH.Remainder.joint_quarter
#print axioms CH.Remainder.many_witnesses
