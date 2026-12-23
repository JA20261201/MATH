import CHRectangle

/-!
# Clipped outgoing degrees in a partition into three parts

The two cross degrees in a row have sum at least m-r, even after clipping
each at m-r. Equality in the total forces equality in every row.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {m r : ℕ}

theorem row_balance (cover : X ∪ Y ∪ Z = V) (sx : X.card = m) (total : V.card = 3*m)
    (rx : Reg R X r) (d : MinThird R V) :
    m*(m-r) ≤ clipped R X Y (m-r) + clipped R X Z (m-r) ∧
    (clipped R X Y (m-r) + clipped R X Z (m-r) ≤ m*(m-r) →
      ∀ x ∈ X, min (out R Y x).card (m-r) + min (out R Z x).card (m-r) = m-r) := by
  have xs : X ⊆ V := (subset_union_left.trans subset_union_left).trans cover.subset
  have low (x : α) (hx : x ∈ X) :
      m-r ≤ min (out R Y x).card (m-r) + min (out R Z x).card (m-r) := by
    have h := d x (xs hx)
    have eq : out R V x = out R X x ∪ out R Y x ∪ out R Z x := by
      unfold out
      rw [← cover, filter_union, filter_union]
    rw [total, eq] at h
    have a := card_union_le (out R X x) (out R Y x)
    have b := card_union_le (out R X x ∪ out R Y x) (out R Z x)
    have c := (rx x hx).1
    omega
  constructor
  · have h := sum_le_sum low
    rw [sum_const_nat (fun _ _ => rfl), sx, sum_add_distrib] at h
    exact h
  intro cap x hx
  by_contra neq
  have h := sum_lt_sum low ⟨x, hx, lt_of_le_of_ne (low x hx) (Ne.symm neq)⟩
  rw [sum_const_nat (fun _ _ => rfl), sx, sum_add_distrib] at h
  exact cap.not_gt h

end CH

#print axioms CH.row_balance
