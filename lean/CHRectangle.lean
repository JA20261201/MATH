import CHParts

/-!
# Lost edges across a forbidden rectangle

If arcs run from a subset of Y to v and from v to a subset of Z,
a directed triangle would be closed by any arc from the latter subset
to the former. The estimate below counts the loss even after each
outdegree into Y has been capped.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

/-- Count edges from X to Y, counting at most k per source vertex. -/
def clipped {α : Type*} (R : α → α → Prop) (X Y : Finset α) (k : ℕ) : ℕ :=
  ∑ x ∈ X, min (out R Y x).card k

/-- Each of the at least m-r out-neighbors of v in Z misses at least
m-2r+1 units of its allowance, since it sends fewer than r arcs to Y. -/
theorem rectangle_bound {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {Y Z V : Finset α} {r m : ℕ} (ys : Y ⊆ V) (zs : Z ⊆ V)
    (sy : Y.card = m) (sz : Z.card = m) (large : 3*r < m)
    (f : Free R V) {v : α} (hv : v ∈ V)
    (high : m-r < (out (flip R) Y v).card) (sends : m-r ≤ (out R Z v).card) :
    clipped R Z Y (m-r) + (m-r)*(m-2*r+1) ≤ m*(m-r) := by
  have loss : ∀ z ∈ Z,
      min (out R Y z).card (m-r) + (if R v z then m-2*r+1 else 0) ≤ m-r := by
    intro z hz
    split
    · rename_i e
      have dis : Disjoint (out R Y z) (out (flip R) Y v) := by
        refine disjoint_left.mpr fun y hy hy' => ?_
        obtain ⟨hyY, zy⟩ := mem_filter.mp hy
        exact f v hv z (zs hz) y (ys hyY) e zy (mem_filter.mp hy').2
      have sub : out R Y z ∪ out (flip R) Y v ⊆ Y :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      have bound := card_le_card sub
      rw [card_union_of_disjoint dis, sy] at bound
      omega
    · exact Nat.add_zero _ ▸ min_le_right _ _
  have total := sum_le_sum loss
  rw [sum_add_distrib, ← sum_filter, sum_const_nat (fun _ _ => rfl),
      sum_const_nat (fun _ _ => rfl), sz] at total
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right (m-2*r+1) sends) _).trans total

end CH

#print axioms CH.rectangle_bound
