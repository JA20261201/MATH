import CHParts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A weighted count for two tight blocks and three remaining vertices

For a vertex of Y the cut bound permits a jump by two in the number
of incoming arcs from X when the last of the three arcs to Z is added.
The affine bound below charges four units per arc to Z for every three
units per arc from X. This retains the stronger bound at zero arcs.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s : ℕ}

private theorem weighted_cap {b c e : ℕ} (he : e ≤ 3) (d : r+2 ≤ b+e)
    (sep : 3*(b+c)+6*r < 4*(3*r+1) ∨ 2*b+c ≤ 3*r+1 ∨ b+2*c ≤ 3*r+1) :
    3*c+3 ≤ 3*r+4*e := by
  omega

/-- A lower bound on the weighted number of arcs into Z. Only X needs
to be vertex-transitive and there is no ordering assumption on the sizes. -/
theorem weighted_lower (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+1) (tz : Z.card = 3) :
    5*X.card+4*Y.card ≤ 3*(∑ z ∈ Z, (out (flip R) X z).card) +
      4*(∑ z ∈ Z, (out (flip R) Y z).card) := by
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
      3*(out (flip R) X y).card+3 ≤ 3*r+4*(out R Z y).card := by
    have a := split y (yv hy)
    rw [(gy y hy).1] at a
    have e : (out R Z y).card ≤ Z.card := card_le_card (filter_subset _ _)
    apply weighted_cap (b := (out R X y).card) (by omega) (by omega)
    have gap : Gap R (out R X y) (out (flip R) X y) := by
      constructor
      · refine disjoint_left.mpr fun u hu hu' => ?_
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        exact o y (yv hy) u (xv ux) yu (mem_filter.mp hu').2
      · intro u hu v hv uv
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        obtain ⟨vx,vy⟩ := mem_filter.mp hv
        exact f y (yv hy) u (xv ux) v (xv vx) yu uv vy
    rw [← sx]
    by_contra! bad
    exact (not_lt_of_ge bad.1) (cut (o.sub xv) (f.sub xv) tx gx
      (filter_subset _ _) (filter_subset _ _) gap bad.2.1 bad.2.2)
  have cross (A B : Finset α) :
      (∑ x ∈ A, (out R B x).card) = ∑ y ∈ B, (out (flip R) A y).card :=
    double_count A B R
  have l := sum_le_sum lo
  have h := sum_le_sum hi
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib, cross X Y, cross X Z] at l
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl), ← mul_sum, ← mul_sum, cross Y Z] at h
  rw [sx] at l
  rw [sy] at h
  rw [sx,sy]
  linarith only [l,h]

end CH

#print axioms CH.weighted_lower
