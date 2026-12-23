import CHParts

/-!
# Passing the minimum outdegree bound to an index graph

Each layer contributes at most r outgoing edges per vertex unless the
index graph permits one additional edge. Counting those additional edges
forces the same one-third minimum outdegree on the index graph.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

theorem high_count {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {R : α → α → Prop} {V : Finset α} {I : Finset ι} {P : ι → Finset α}
    {r : ℕ} {D : ι → ι → Prop}
    (cover : I.biUnion P = V) (pair : (I : Set ι).PairwiseDisjoint P)
    (size : ∀ i ∈ I, (P i).card = 3*r+1) (d : MinThird R V)
    (cap : ∀ i ∈ I, ∀ j ∈ I, ∀ v ∈ P i,
      (out R (P j) v).card ≤ r + (if D i j then 1 else 0)) : MinThird D I := by
  intro i hi
  have n : V.card = I.card * (3*r+1) := by
    rw [← cover, card_biUnion pair, sum_const_nat size]
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (P i).card by rw [size i hi]; omega)
  have hV : v ∈ V := by
    rw [← cover]
    exact mem_biUnion.mpr ⟨i,hi,hv⟩
  have lower := d v hV
  have upper : (out R V v).card ≤ I.card * r + (out D I i).card := by
    calc
      _ = ∑ j ∈ I, (out R (P j) v).card := by
        unfold out
        simp only [filter_card_sum]
        rw [← cover, sum_biUnion pair]
      _ ≤ ∑ j ∈ I, (r + if D i j then 1 else 0) :=
        sum_le_sum fun j hj => cap i hi j hj v hv
      _ = _ := by
        rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl)]
        unfold out
        rw [filter_card_sum]
  rw [n] at lower
  linarith only [lower, upper]

end CH

#print axioms CH.high_count
