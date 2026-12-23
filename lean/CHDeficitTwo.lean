import CHTwoTraffic
import CHTwoArithmetic
import CHDivisorGap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Defects one and two with three extra vertices

The upper count uses both orders but no divisor condition. If the
count in the other direction fails, a vertex must send to all three
extra vertices and witness a near-extremal separation in the first part.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s : ℕ}

namespace Remainder

/-- An exceptional vertex sends to the whole remainder. The separated
sets inside the opposite part have the extremal sizes. -/
def Exceptional (R : α → α → Prop) (X Y Z : Finset α) (r u : ℕ) : Prop :=
  ∃ y ∈ Y, (out R Z y).card = 3 ∧ (out R X y).card+1 = r ∧
    (out (flip R) X y).card = r+u+2 ∧ 3+u ∣ X.card

theorem exceptional_of_low {u : ℕ}
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+u) (sy : Y.card + u = 3*s+3) (tz : Z.card = 3)
    (side : u = 1 ∨ (u = 2 ∧ 2*Y.card ≤ X.card))
    (low : 3*((∑ z ∈ Z, (out (flip R) X z).card)+(∑ z ∈ Z, (out (flip R) Y z).card)) <
      4*(X.card+Y.card)) : Exceptional R X Y Z r u := by
  by_contra nope
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) :
      r+s+2 ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
    have h := d v hv
    unfold out at h
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h

  have lo (x : α) (hx : x ∈ X) : s+2 ≤ (out R Y x).card + (out R Z x).card := by
    have a := split x (xv hx)
    rw [(gx x hx).1] at a
    omega
  have hi (y : α) (hy : y ∈ Y) :
      (out (flip R) X y).card+2 ≤ r+u+(out R Z y).card := by
    have := split y (yv hy)
    have := (gy y hy).1
    have : (out R Z y).card ≤ Z.card := card_le_card (filter_subset _ _)
    have := (cut_profile o f xv tx gx (yv hy)).2
    by_contra! bad
    have gap : Gap R (out R X y) (out (flip R) X y) := by
      constructor
      · refine disjoint_left.mpr fun u hu hu' => ?_
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        exact o y (yv hy) u (xv ux) yu (mem_filter.mp hu').2
      · intro u hu v hv uv
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        obtain ⟨vx,vy⟩ := mem_filter.mp hv
        exact f y (yv hy) u (xv ux) v (xv vx) yu uv vy

    have div := divisor_gap (B := out R X y) (C := out (flip R) X y) (o.sub xv) (f.sub xv) tx gx sx (by omega) (by omega)
      (filter_subset _ _) (filter_subset _ _) gap (by omega) (by omega)
    exact nope ⟨y,hy,by omega,by omega,by omega,div⟩
  have cross (A B : Finset α) :
      (∑ x ∈ A, (out R B x).card) = ∑ y ∈ B, (out (flip R) A y).card :=
    double_count A B R
  have l := sum_le_sum lo
  have h := sum_le_sum hi
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib, cross X Y, cross X Z] at l
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl), cross Y Z] at h

  rcases side with h1 | ⟨h2,ord⟩
  · subst u
    have eq : Y.card = 3*s+2 := by omega
    rw [sx] at l
    rw [eq] at h
    rw [sx,eq] at low
    linarith only [l,h,low]
  subst u
  have eq : Y.card = 3*s+1 := by omega
  rw [sx] at l
  rw [eq] at h
  rw [sx,eq] at low ord
  linarith only [l,h,low,ord]

theorem low_two (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3) :
    3*((∑ z ∈ Z, (out (flip R) X z).card)+(∑ z ∈ Z, (out (flip R) Y z).card)) <
      4*(X.card+Y.card) := by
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
      18*((out (flip R) X z).card+(out (flip R) Y z).card)+9*(out (flip R) Z z).card <
        8*(X.card+Y.card)+9*(out R Z z).card := by
    have bx := cut_profile o f xv tx gx (zs hz)
    have by' := cut_profile o f yv ty gy (zs hz)
    have mix := two_traffic xy rest o f d ty gx gy sy (by decide) tz hz
    have rev : s*(out R X z).card ≤ (Y.card - (out (flip R) Y z).card)*(r+1) := by
      rw [union_comm X Y] at rest o f d
      rw [Nat.add_comm r s] at d
      exact two_traffic xy.symm rest o f d tx gy gx sx (by decide) tz hz
    have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
      rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
    have deg : MinThird R (X ∪ Y ∪ Z) := fun v hv => by have := d v hv; omega
    have g : ∀ v ∈ X ∪ Y ∪ Z, (X ∪ Y ∪ Z).card+0 ≤ 3*(out R (X ∪ Y ∪ Z) v).card := deg
    have bnd := indegree_fifteen o f g (by omega) (zs hz)
    have eq : (out (flip R) (X ∪ Y ∪ Z) z).card =
        (out (flip R) X z).card+(out (flip R) Y z).card+(out (flip R) Z z).card := by
      unfold out
      rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
        filter_union,card_union_of_disjoint (disjoint_filter_filter xy)]
    apply two_arithmetic_all sx sy (by omega) (pair z hz) (split z (zs hz)) bx.1 by'.1 _ _ _ _ _ mix rev
    · intro hd
      have := pair_cap xv yv zs o f d rfl tz gy hz hd
      omega
    · intro hb
      have := pair_cap yv xv zs o f d (by rw [union_comm Y X]) tz gx hz hb
      omega
    · by_cases small : X.card ≤ 4
      · intro hb hx
        have := bx.2
        omega
      exact quarter_profile o f xv tx gx (zs hz) (by omega)
    · intro hn
      exact quarter_profile o f yv ty gy (zs hz) (by omega)
    · have := by'.2
      omega
  have ub := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) point
  simp only [sum_add_distrib, ← mul_sum, sum_const_nat (fun _ _ => rfl),tz] at ub
  have : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
    double_count Z Z R
  omega

end Remainder
end CH
#print axioms CH.Remainder.exceptional_of_low
#print axioms CH.Remainder.low_two
