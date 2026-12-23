import CHParts

/-!
# A bound on the three cyclic arc counts

A triple of vertices, one in each part, can realize at most two of the
three cyclic arcs. We first count over the third vertex, then the other two.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} {R : α → α → Prop} {X Y Z V : Finset α} {m : ℕ}

/-- Number of arcs from X into Y. -/
def arcs (R : α → α → Prop) (X Y : Finset α) : ℕ := ∑ x ∈ X, (out R Y x).card

variable [DecidableEq α]

/-- In a triangle-free graph three cyclic arc counts total at most 2m². -/
theorem cyclic_bound (cover : X ∪ Y ∪ Z = V) (sx : X.card = m) (sy : Y.card = m)
    (sz : Z.card = m) (pos : 0 < m) (f : Free R V) :
    arcs R X Y + arcs R Y Z + arcs R Z X ≤ 2*m*m := by
  have xs : X ⊆ V := (subset_union_left.trans subset_union_left).trans cover.subset
  have ys : Y ⊆ V := (subset_union_right.trans subset_union_left).trans cover.subset
  have zs : Z ⊆ V := subset_union_right.trans cover.subset
  have pair (x : α) (hx : x ∈ X) (y : α) (hy : y ∈ Y) :
      (if R x y then m else 0) + (out R Z y).card + (out (flip R) Z x).card ≤ 2*m := by
    split
    · next e =>
      have di : Disjoint (out R Z y) (out (flip R) Z x) := by
        refine disjoint_left.mpr fun z hz hz' => ?_
        obtain ⟨hz,ey⟩ := mem_filter.mp hz
        exact f x (xs hx) y (ys hy) z (zs hz) e ey (mem_filter.mp hz').2
      have count : (out R Z y ∪ out (flip R) Z x).card ≤ Z.card :=
        card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      rw [card_union_of_disjoint di] at count
      omega
    · have a : (out R Z y).card ≤ Z.card := card_le_card (filter_subset _ _)
      have b : (out (flip R) Z x).card ≤ Z.card := card_le_card (filter_subset _ _)
      omega
  have row (x : α) (hx : x ∈ X) :
      m * (out R Y x).card + arcs R Y Z + m * (out (flip R) Z x).card ≤ m * (2*m) := by
    have h := sum_le_sum (pair x hx)
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter,
      sum_const_nat (fun _ _ => rfl), sum_const_nat (fun _ _ => rfl),
      sum_const_nat (fun _ _ => rfl), sy, Nat.mul_comm _ m] at h
    exact h
  have sum := sum_le_sum row
  have factor (g : α → ℕ) : (∑ x ∈ X, m * g x) = m * ∑ x ∈ X, g x :=
    sum_nsmul X m g
  have incoming : (∑ x ∈ X, (out (flip R) Z x).card) = arcs R Z X :=
    (double_count Z X R).symm
  rw [sum_add_distrib, sum_add_distrib, factor, factor, incoming,
    sum_const_nat (fun _ _ => rfl), sum_const_nat (fun _ _ => rfl), sx] at sum
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (2*m) m]
  exact sum

end CH

#print axioms CH.cyclic_bound
