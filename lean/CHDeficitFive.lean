import CHProfiles
import CHFiveTraffic
import CHFiveArithmetic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Three extra vertices with two transitive orders 3r+1 and 3s+5
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s : ℕ}



theorem triangle_deficit_five (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+5) (tz : Z.card = 3) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  let q := r+s+3
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; unfold q; omega
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) :
      q ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
    have h := d v hv
    unfold out at h
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h


  have lo (x : α) (hx : x ∈ X) : s+3 ≤ (out R Y x).card + (out R Z x).card := by
    have a := split x (xv hx)
    rw [(gx x hx).1] at a
    omega
  have hi (y : α) (hy : y ∈ Y) :
      3*(out (flip R) X y).card+3 ≤ 3*r+2*(out R Z y).card := by
    have := split y (yv hy)
    have := (gy y hy).1
    have : (out R Z y).card ≤ Z.card := card_le_card (filter_subset _ _)
    have := (Remainder.cut_profile o f xv tx gx (yv hy)).2
    omega
  have cross (A B : Finset α) :
      (∑ x ∈ A, (out R B x).card) = ∑ y ∈ B, (out (flip R) A y).card :=
    double_count A B R
  have l := sum_le_sum lo
  have h := sum_le_sum hi
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib, cross X Y, cross X Z] at l
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl), ← mul_sum, ← mul_sum, cross Y Z] at h


  have num : 4*(X.card+Y.card) ≤ 3*(∑ z ∈ Z, (out (flip R) X z).card) +
      2*(∑ z ∈ Z, (out (flip R) Y z).card) := by
    rw [sx] at l
    rw [sy] at h
    rw [sx,sy]
    linarith only [l,h]
  have pair (z : α) (hz : z ∈ Z) :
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


  have point (z : α) (hz : z ∈ Z) :
      18*(out (flip R) X z).card+12*(out (flip R) Y z).card+9*(out (flip R) Z z).card <
        8*(X.card+Y.card)+9*(out R Z z).card := by
    have g : ∀ v ∈ X ∪ Y ∪ Z, (X ∪ Y ∪ Z).card+0 ≤ 3*(out R (X ∪ Y ∪ Z) v).card := deg
    have bnd := indegree_fifteen o f g (by omega) (zs hz)
    have eq : (out (flip R) (X ∪ Y ∪ Z) z).card =
        (out (flip R) X z).card+(out (flip R) Y z).card+(out (flip R) Z z).card := by
      unfold out
      rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
        filter_union,card_union_of_disjoint (disjoint_filter_filter xy)]
    have bx := Remainder.cut_profile o f xv tx gx (zs hz)
    have by' := Remainder.cut_profile o f yv ty gy (zs hz)
    obtain ⟨mix,mix1⟩ := five_traffic xy rest o f d ty gx gy sy tz hz
    apply five_arithmetic sx sy (pair z hz) (split z (zs hz)) bx.1 by'.1 _ _ _ _ mix mix1
    · omega
    · intro hd
      have := Remainder.pair_cap xv yv zs o f d rfl tz gy hz hd
      omega
    · by_cases small : X.card ≤ 4
      · intro hb hx
        have := bx.2
        omega
      exact Remainder.quarter_profile o f xv tx gx (zs hz) (by omega)
    · have := by'.2
      omega
  have ub := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) point
  simp only [sum_add_distrib, ← mul_sum, sum_const_nat (fun _ _ => rfl),tz] at ub
  have : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
    double_count Z Z R
  omega
end CH
#print axioms CH.triangle_deficit_five
