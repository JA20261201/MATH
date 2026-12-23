import CHBalance
import CHRegular
import CHSeymour

/-!
# Triangle criteria from the degree estimates and the second neighborhood theorem

No hypothesis on a quotient graph or connections between pairs of large
subsets is used. Different vertices of the same part may distribute their
outgoing arcs differently.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {R : α → α → Prop} {V : Finset α} {I : Finset ι}
    {P : ι → Finset α} {r u : ι → ℕ}

/-- The semidegree consequence of the second neighborhood theorem. -/
theorem triangle_semidegree (ne : V.Nonempty) (o : Oriented R V) (d : MinThird R V)
    (lo : MinThird (flip R) V) : ¬ Free R V :=
  triangle_of_min_indegree ne o d lo (seymour ne o)

/-- A triangle-free graph cannot have all indegrees bounded by the rounded
threshold while all outdegrees meet it. -/
theorem triangle_capped (ne : V.Nonempty) (o : Oriented R V) (d : MinThird R V)
    (cap : ∀ v ∈ V, 3 * (out (flip R) V v).card ≤ 3 * ((V.card + 2) / 3)) : ¬ Free R V :=
  triangle_of_indegree_cap ne o d cap (seymour ne o)

/-- With three possibly unequal parts the only cross-degree constraints
are lower bounds. Parts need not select destinations. -/
theorem triangle_three_balanced (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r i + u i)
    (res : ∀ i ∈ I, 1 ≤ u i ∧ u i ≤ 2) (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (low : ∀ i ∈ I, ∀ v ∈ V, r i ≤ (out R (P i) v).card)
    (order : I.card = 3) : ¬ Free R V := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < I.card by omega)
  have pos : 0 < (P i).card := by have := res i hi; rw [size i hi]; omega
  have ne := (card_pos.mp pos).mono (biUnion_subset.mp cover.subset i hi)
  exact fun f => triangle_capped ne o d
    (balance_three cover pair size res o d vt reg low order f) f

/-- Up to five units of total remainder, including a part of size 3r+3. -/
theorem triangle_small_remainder (ne : V.Nonempty) (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r i + u i)
    (res : ∀ i ∈ I, 1 ≤ u i ∧ u i ≤ 3) (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (low : ∀ i ∈ I, ∀ v ∈ V, r i ≤ (out R (P i) v).card)
    (small : (∑ i ∈ I, u i) ≤ 5) : ¬ Free R V :=
  fun f => triangle_capped ne o d (balance_small cover pair size res o d vt reg low small f) f

/-- The same lower bounds allow up to five parts of sizes 3rᵢ+1. -/
theorem triangle_up_to_five (ne : V.Nonempty) (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r i + 1)
    (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (low : ∀ i ∈ I, ∀ v ∈ V, r i ≤ (out R (P i) v).card)
    (order : I.card ≤ 5) : ¬ Free R V :=
  fun f => triangle_capped ne o d (balance_five cover pair size o d vt reg low order f) f

end CH

#print axioms CH.triangle_semidegree
#print axioms CH.triangle_capped
#print axioms CH.triangle_three_balanced
#print axioms CH.triangle_small_remainder
#print axioms CH.triangle_up_to_five
