import CHJointCount

/-!
# A forced vertex at orders 28, 35 and 3

The two witness counts leave at least five and twelve predecessors at
each extra vertex. If all adjusted indegrees were below the target,
their sum would force an even larger indegree at a sink of the extra
set. At a vertex reaching the target both cuts must be tight, and the
fiber sizes determine the two outgoing counts.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α}

namespace Remainder

theorem sink_three (o : Oriented R Z) (f : Free R Z) (tz : Z.card = 3) :
    ∃ z ∈ Z, (out R Z z).card = 0 := by
  by_contra! bad
  have d : ∀ z ∈ Z, Z.card+0 ≤ 3*(out R Z z).card :=
    fun z hz => by have := bad z hz; omega
  have lt (z : α) (hz : z ∈ Z) : (out (flip R) Z z).card < (out R Z z).card := by
    have := indegree_slack o f d hz
    have := bad z hz
    omega
  exact (double_count Z Z R).not_gt
    (sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) lt)

private theorem at_target {b d e x y : ℕ}
    (sent : 22 ≤ b+d+e) (small : e ≤ 2) (hx : 5 ≤ x) (hy : 12 ≤ y)
    (cutX : 0 < b → 0 < x → b+x ≤ 20 ∧ (b+x = 20 → 4 ∣ b))
    (cutY : 0 < d → 0 < y → d+y ≤ 25 ∧ (d+y = 25 → 5 ∣ d))
    (high : 23+e ≤ x+y) :
    b=12 ∧ d=10 ∧ x=8 ∧ y=15 ∧ e=0 := by
  have ub : b ≤ 15 := by
    by_cases p : 0 < b
    · have := cutX p (by omega)
      omega
    omega
  have yd := cutY (by omega) (by omega)
  have xb := cutX (by omega) (by omega)
  have bd := xb.2 (by omega)
  have dd := yd.2 (by omega)
  have cases : d=5 ∨ d=10 := by omega
  omega

end Remainder

open Remainder

theorem perfect_extra (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X 9) (gy : Reg R Y 11)
    (sx : X.card = 28) (sy : Y.card = 35) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z))
    (cutX : ∀ z ∈ Z, 0 < (out R X z).card → 0 < (out (flip R) X z).card →
      (out R X z).card+(out (flip R) X z).card ≤ 20 ∧
      ((out R X z).card+(out (flip R) X z).card = 20 → 4 ∣ (out R X z).card))
    (cutY : ∀ z ∈ Z, 0 < (out R Y z).card → 0 < (out (flip R) Y z).card →
      (out R Y z).card+(out (flip R) Y z).card ≤ 25 ∧
      ((out R Y z).card+(out (flip R) Y z).card = 25 → 5 ∣ (out R Y z).card)) :
    ∃ z ∈ Z, (out R X z).card = 12 ∧ (out R Y z).card = 10 ∧
      (out (flip R) X z).card = 8 ∧ (out (flip R) Y z).card = 15 ∧
      (out R Z z).card = 0 ∧ 12 ≤ (witnesses R X Y Z 9 1).card := by
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have ex : contact R X Z 320 := by
    intro z hz p q
    have := (cutX z hz p q).1
    omega
  have ey : contact R Y Z 400 := by
    intro z hz p q
    have := (cutY z hz p q).1
    omega
  have budget := contact_sum xy rest o deg tx ty gx gy sx sy tz f
    (by omega) (by decide) (by decide) ex ey
  obtain ⟨a,c⟩ := both_counts xy rest o deg tx ty gx gy sx sy tz f
  let T := fromPart R X Z + fromPart R Y Z
  have bound : T ≤ 72 := by unfold T; omega
  have left : 84 ≤ T+(witnesses R X Y Z 9 1).card := by unfold T; omega
  have right : 77 ≤ T+(witnesses R Y X Z 11 2).card := by unfold T; omega
  have got (z : α) (hz : z ∈ Z) :
      84 ≤ T+(out (flip R) Y z).card ∧ 77 ≤ T+(out (flip R) X z).card := by
    have := card_le_card (witness_subset (R := R) (X := X) (Y := Y) (r := 9) (u := 1) tz hz)
    have := card_le_card (witness_subset (R := R) (X := Y) (Y := X) (r := 11) (u := 2) tz hz)
    omega
  have target : ∃ z ∈ Z, 23+(out R Z z).card ≤
      (out (flip R) X z).card+(out (flip R) Y z).card := by
    by_contra! bad
    have le := sum_le_sum (extra_pair zs o tz)
    have ub := sum_le_sum (show ∀ z ∈ Z,
        (out (flip R) X z).card+(out (flip R) Y z).card ≤ 22+(out R Z z).card from
      fun z hz => by have := bad z hz; omega)
    have eq : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
      double_count Z Z R
    rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),tz] at le
    rw [sum_add_distrib,sum_add_distrib,sum_const_nat (fun _ _ => rfl),tz] at ub
    have low : T ≤ 69 := by unfold T fromPart; omega
    obtain ⟨z,hz,sink⟩ := sink_three (o.sub zs) (f.sub zs) tz
    have := got z hz
    have := bad z hz
    omega
  obtain ⟨z,hz,high⟩ := target
  have sent : 22 ≤ (out R X z).card+(out R Y z).card+(out R Z z).card := by
    have h := deg z (zs hz)
    unfold out at h
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,
      filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at h
    unfold out
    omega
  have := extra_pair zs o tz z hz
  have := got z hz
  obtain ⟨b,d,x,y,e⟩ := at_target sent (by omega) (by omega) (by omega)
    (cutX z hz) (cutY z hz) high
  exact ⟨z,hz,b,d,x,y,e,by omega⟩

end CH
#print axioms CH.perfect_extra
#print axioms CH.Remainder.sink_three
