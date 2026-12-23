import CHParts

/-!
# Two parts with large outdegrees in both directions

Only the first induced subgraph needs a transitive automorphism group.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y : Finset α} {r : ℕ}

/-- If each vertex has more than r outgoing edges to the other part,
averaging at Y gives a vertex with more than r incoming edges as well.
Its two neighborhoods in X contradict the strict cut bound. -/
theorem high_pair (hx : X.card = 3*r+1) (hy : Y.card = 3*r+1)
    (dis : Disjoint X Y) (o : Oriented R (X ∪ Y)) (tx : VT R X) (gx : Reg R X r)
    (xy : ∀ x ∈ X, r < (out R Y x).card) (yx : ∀ y ∈ Y, r < (out R X y).card) :
    ¬ Free R (X ∪ Y) := by
  intro f
  have pos : 0 < Y.card := by omega
  obtain ⟨y, hY, hmax⟩ := Y.exists_max_image (fun z => (out (flip R) X z).card)
    (card_pos.mp pos)
  have hc : r + 1 ≤ (out (flip R) X y).card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      Y.card * (r + 1) = X.card * (r + 1) := by rw [hx, hy]
      _ = ∑ _ ∈ X, (r + 1) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ x ∈ X, (out R Y x).card := sum_le_sum fun x h => xy x h
      _ = ∑ z ∈ Y, (out (flip R) X z).card := double_count X Y R
      _ ≤ ∑ _ ∈ Y, (out (flip R) X y).card := sum_le_sum hmax
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have hb := yx y hY
  have outside : y ∈ (X ∪ Y) \ X :=
    mem_sdiff.mpr ⟨mem_union_right X hY, disjoint_left.mp dis.symm hY⟩
  have hv := (mem_sdiff.mp outside).1
  have gap : Gap R (out R X y) (out (flip R) X y) := by
    constructor
    · apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨h, e⟩ := mem_filter.mp hz
      exact o y hv z (mem_union_left Y h) e (mem_filter.mp hz').2
    · intro u hu v hv' e
      obtain ⟨huX, eu⟩ := mem_filter.mp hu
      obtain ⟨hvX, ev⟩ := mem_filter.mp hv'
      exact f y hv u (mem_union_left Y huX) v (mem_union_left Y hvX) eu e ev
  have h := cut (B := out R X y) (C := out (flip R) X y)
    (o.sub subset_union_left) (f.sub subset_union_left) tx gx
    (filter_subset _ _) (filter_subset _ _) gap (by omega) (by omega)
  omega

end CH

#print axioms CH.high_pair
