import CHRectangle
import CHPrime

/-!
# Counting both directions across a pair of parts

Expansion bounds the incoming degree at each vertex sending an arc to
the opposite part. For vertices sending no such arc we state the needed
bound separately. Equality of the two clipped edge counts with their
combined allowance forces equality at every vertex of the first part.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

/-- Vertices in X that send no edge to Y receive at most k from Y. -/
def Safe {α : Type*} (R : α → α → Prop) (X Y : Finset α) (k : ℕ) : Prop :=
  ∀ v ∈ X, (out R Y v).card = 0 → (out (flip R) Y v).card ≤ k

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y V : Finset α} {r m : ℕ}

/-- A bound for a pair of equal parts and its pointwise equality case. -/
theorem pair_safe (xs : X ⊆ V) (ys : Y ⊆ V) (sx : X.card = m) (sy : Y.card = m)
    (o : Oriented R V) (f : Free R V) (ey : Expands R Y r)
    (safe : Safe R X Y (m-r)) :
    clipped R X Y (m-r) + clipped R Y X (m-r) ≤ m*(m-r) ∧
    (m*(m-r) ≤ clipped R X Y (m-r) + clipped R Y X (m-r) →
      ∀ x ∈ X, (out (flip R) Y x).card + min (out R Y x).card (m-r) = m-r) := by
  let w := fun x => (out (flip R) Y x).card + min (out R Y x).card (m-r)
  have pointwise : ∀ x ∈ X, w x ≤ m-r := by
    intro x hx
    by_cases h : (out R Y x).card = 0
    · have := safe x hx h
      unfold w
      omega
    · have h' := incoming_expand ys o f ey (xs hx) (Nat.pos_of_ne_zero h)
      rw [sy] at h'
      exact h'
  have reverse : clipped R Y X (m-r) ≤ ∑ x ∈ X, (out (flip R) Y x).card := by
    calc
      _ ≤ ∑ y ∈ Y, (out R X y).card := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := double_count Y X R
  have lower : clipped R X Y (m-r) + clipped R Y X (m-r) ≤ ∑ x ∈ X, w x := by
    unfold w
    rw [sum_add_distrib, Nat.add_comm (clipped R X Y (m-r))]
    exact Nat.add_le_add_right reverse _
  have upper := sum_le_sum pointwise
  have count : (∑ _ ∈ X, (m-r)) = m*(m-r) := by
    rw [sum_const_nat (fun _ _ => rfl), sx]
  refine ⟨lower.trans (upper.trans_eq count), ?_⟩
  intro tight x hx
  have eq := count.le.trans (tight.trans lower)
  have rest := sum_le_sum (s := X.erase x) (fun y hy => pointwise y (mem_erase.mp hy).2)
  rw [← X.sum_erase_add (fun _ => m-r) hx, ← X.sum_erase_add w hx] at eq
  change w x = m-r
  have := pointwise x hx
  omega

end CH

#print axioms CH.pair_safe
