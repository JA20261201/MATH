import CHFifteen
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A block of order 3r+1 and a second block with deficit at least eight

Add a global indegree estimate to a local cut count on the first interior.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s : ℕ}


/-- No regularity or transitivity is needed on Y. -/
theorem triangle_high_deficit (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (gx : Reg R X r) (gy : ∀ y ∈ Y, (out R Y y).card ≤ s)
    (sx : X.card = 3*r+1) (sy : 3*s+8 ≤ Y.card) (tz : Z.card = 3) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  let q := ((X ∪ Y ∪ Z).card+2)/3
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have third : X.card+Y.card+3 ≤ 3*q := by unfold q; omega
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

  have cut_at (y : α) (hy : y ∈ X ∪ Y ∪ Z) :
      let b := (out R X y).card
      let c := (out (flip R) X y).card
      3*(b+c)+6*r < 4*X.card ∨ 2*b+c ≤ X.card ∨ b+2*c ≤ X.card := by
    have gap : Gap R (out R X y) (out (flip R) X y) := by
      constructor
      · refine disjoint_left.mpr fun u hu hu' => ?_
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        exact o y hy u (xv ux) yu (mem_filter.mp hu').2
      · intro u hu v hv uv
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        obtain ⟨vx,vy⟩ := mem_filter.mp hv
        exact f y hy u (xv ux) v (xv vx) yu uv vy
    dsimp only
    by_contra! bad
    exact (not_lt_of_ge bad.1) (cut (o.sub xv) (f.sub xv) tx gx
      (filter_subset _ _) (filter_subset _ _) gap bad.2.1 bad.2.2)

  have lo (x : α) (hx : x ∈ X) : q-r ≤ (out R Y x).card + (out R Z x).card := by
    have a := split x (xv hx)
    rw [(gx x hx).1] at a
    omega
  have hi (y : α) (hy : y ∈ Y) :
      2*(out (flip R) X y).card+3 ≤ 2*r+(out R Z y).card := by
    have := split y (yv hy)
    have := gy y hy
    have : (out R Z y).card ≤ Z.card := card_le_card (filter_subset _ _)
    have := cut_at y (yv hy)
    omega
  have cross (A B : Finset α) :
      (∑ x ∈ A, (out R B x).card) = ∑ y ∈ B, (out (flip R) A y).card :=
    double_count A B R
  have l := sum_le_sum lo
  have h := sum_le_sum hi
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib, cross X Y, cross X Z] at l
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl), ← mul_sum, cross Y Z] at h

  have num : 8*X.card+11*Y.card ≤ 6*(∑ z ∈ Z, (out (flip R) X z).card) +
      3*(∑ z ∈ Z, (out (flip R) Y z).card) := by
    have diff : q-r+r = q := by omega
    have aux := Nat.mul_le_mul_left X.card third
    rw [sx] at l aux ⊢
    linarith only [l,h,aux,congrArg ((3*r+1) * ·) diff]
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
      36*(out (flip R) X z).card+18*(out (flip R) Y z).card+12 <
        16*X.card+22*Y.card+12*(out R Z z).card := by
    have g : ∀ v ∈ X ∪ Y ∪ Z, (X ∪ Y ∪ Z).card+0 ≤ 3*(out R (X ∪ Y ∪ Z) v).card := deg
    have bnd := indegree_fifteen o f g (by omega) (zs hz)
    have cut := cut_at z (zs hz)
    have row := split z (zs hz)
    have t := pair z hz
    have dis : Disjoint (out R Y z) (out (flip R) Y z) := by
      refine disjoint_left.mpr fun w h h' => ?_
      obtain ⟨hw,edge⟩ := mem_filter.mp h
      exact o z (zs hz) w (yv hw) edge (mem_filter.mp h').2
    have c : (out R Y z ∪ out (flip R) Y z).card ≤ Y.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis] at c
    have eq : (out (flip R) (X ∪ Y ∪ Z) z).card =
        (out (flip R) X z).card+(out (flip R) Y z).card+(out (flip R) Z z).card := by
      unfold out
      rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
        filter_union,card_union_of_disjoint (disjoint_filter_filter xy)]
    omega

  have dp := sum_le_sum pair
  have ub := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) point
  simp only [sum_add_distrib, ← mul_sum, sum_const_nat (fun _ _ => rfl),tz] at ub dp
  have : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
    double_count Z Z R
  omega

end CH
#print axioms CH.triangle_high_deficit
