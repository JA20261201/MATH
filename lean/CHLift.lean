import CHHigh
import CHCount
import CHRoute

/-!
# Detecting triangles when out-neighbors are distributed across many parts

A marked direction i → j guarantees more than r out-neighbors in j
for every vertex of i. A directed triangle of marked directions lifts
if its middle pair connects every two subsets larger than r.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {R : α → α → Prop} {V X Y Z : Finset α} {I : Finset ι}
    {P : ι → Finset α} {D : ι → ι → Prop} {r : ℕ}

/-- Every pair of subsets of the specified sizes has a forward arc. -/
def Links (R : α → α → Prop) (r : ℕ) (Y Z : Finset α) : Prop :=
  ∀ A ⊆ Y, ∀ B ⊆ Z, r < A.card → r < B.card → ∃ y ∈ A, ∃ z ∈ B, R y z

omit [DecidableEq α] in
/-- Only the middle direction needs the large-set condition. -/
theorem lift_three (hx : X.card = 3*r+1) (hz : Z.card = 3*r+1)
    (sx : X ⊆ V) (sy : Y ⊆ V) (sz : Z ⊆ V)
    (xy : ∀ x ∈ X, r < (out R Y x).card)
    (zx : ∀ z ∈ Z, r < (out R X z).card) (gap : Links R r Y Z) :
    ¬ Free R V := by
  intro f
  have pos : 0 < X.card := by omega
  obtain ⟨x,hx',mx⟩ := X.exists_max_image (fun v => (out (flip R) Z v).card) (card_pos.mp pos)
  have high : r + 1 ≤ (out (flip R) Z x).card := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      X.card * (r + 1) = Z.card * (r + 1) := by rw [hx,hz]
      _ = ∑ _ ∈ Z, (r + 1) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ z ∈ Z, (out R X z).card := sum_le_sum zx
      _ = ∑ v ∈ X, (out (flip R) Z v).card := double_count Z X R
      _ ≤ ∑ _ ∈ X, (out (flip R) Z x).card := sum_le_sum mx
      _ = _ := sum_const_nat (fun _ _ => rfl)
  obtain ⟨y,ya,z,zb,e⟩ := gap _ (filter_subset _ _) _ (filter_subset _ _) (xy x hx') high
  obtain ⟨hy,ex⟩ := mem_filter.mp ya
  obtain ⟨hz',ez⟩ := mem_filter.mp zb
  exact f _ (sx hx') _ (sy hy) _ (sz hz') ex e ez

/-- The quotient need only satisfy the triangle implication in its own
right. No instance of the general conjecture is assumed in the corollaries. -/
theorem triangle_of_quotient (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r+1)
    (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) r)
    (cap : ∀ i ∈ I, ∀ j ∈ I, ∀ v ∈ P i, (out R (P j) v).card ≤ r + (if D i j then 1 else 0))
    (high : ∀ i ∈ I, ∀ j ∈ I, D i j → ∀ v ∈ P i, r < (out R (P j) v).card)
    (links : ∀ i ∈ I, ∀ j ∈ I, D i j → Links R r (P i) (P j))
    (base : Oriented D I → MinThird D I → ¬ Free D I) : ¬ Free R V := by
  intro f
  have sub : ∀ i ∈ I, P i ⊆ V := biUnion_subset.mp cover.subset
  have od : Oriented D I := by
    intro i hi j hj ij ji
    by_cases e : i = j
    · subst j
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (P i).card by have := size i hi; omega)
      have bad := high i hi i hi ij v hv
      rw [(reg i hi v hv).1] at bad
      exact (lt_irrefl r) bad
    have ss := union_subset (sub i hi) (sub j hj)
    exact high_pair (size i hi) (size j hj) (pair hi hj e) (o.sub ss)
      (vt i hi) (reg i hi) (high i hi j hj ij) (high j hj i hi ji) (f.sub ss)
  apply base od (high_count cover pair size d cap)
  intro i hi j hj k hk ij jk ki
  exact lift_three (size i hi) (size k hk) (sub i hi) (sub j hj) (sub k hk)
    (high i hi j hj ij) (high k hk i hi ki) (links j hj k hk jk) f


private theorem small_index (order : I.card = 3) (o : Oriented D I)
    (d : MinThird D I) : ¬ Free D I := by
  intro free
  have step : ∀ i, ∃ j, i ∈ I → j ∈ I ∧ D i j := by
    intro i
    by_cases hi : i ∈ I
    · have := d i hi
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (out D I i).card by omega)
      exact ⟨j, fun _ => mem_filter.mp hj⟩
    · exact ⟨i, fun h => (hi h).elim⟩
  choose next h using step
  have move : ∀ i ∈ I, next i ≠ i := by
    intro i hi e
    have loop := (h i hi).2
    rw [e] at loop
    exact o i hi i hi loop loop
  have count : (∑ _i ∈ I, (1 : ℕ)) = 3 := by simp [order]
  rcases short_route I next (fun _ => 1) (card_pos.mp (by omega))
    (fun i hi => (h i hi).1) move (by intros; omega) (by intros; omega) with
    ⟨i,hi,e⟩|⟨i,hi,e⟩
  · obtain ⟨hj,ij⟩ := h i hi
    have ji := (h _ hj).2
    rw [e] at ji
    exact o _ hi _ hj ij ji
  · obtain ⟨hj,ij⟩ := h i hi
    obtain ⟨hk,jk⟩ := h _ hj
    have ki := (h _ hk).2
    rw [e] at ki
    exact free _ hi _ hj _ hk ij jk ki

/-- Three equal parts with distributed degrees. -/
theorem triangle_distributed_three (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r+1)
    (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) r)
    (cap : ∀ i ∈ I, ∀ j ∈ I, ∀ v ∈ P i, (out R (P j) v).card ≤ r + (if D i j then 1 else 0))
    (high : ∀ i ∈ I, ∀ j ∈ I, D i j → ∀ v ∈ P i, r < (out R (P j) v).card)
    (links : ∀ i ∈ I, ∀ j ∈ I, D i j → Links R r (P i) (P j))
    (order : I.card = 3) : ¬ Free R V :=
  triangle_of_quotient cover pair size o d vt reg cap high links (small_index order)

/-- Arbitrarily many equal parts. Only the index graph needs a partition
into two internally vertex-transitive pieces. -/
theorem triangle_distributed_two_groups {A B : Finset ι} (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r+1)
    (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) r)
    (cap : ∀ i ∈ I, ∀ j ∈ I, ∀ v ∈ P i, (out R (P j) v).card ≤ r + (if D i j then 1 else 0))
    (high : ∀ i ∈ I, ∀ j ∈ I, D i j → ∀ v ∈ P i, r < (out R (P j) v).card)
    (links : ∀ i ∈ I, ∀ j ∈ I, D i j → Links R r (P i) (P j))
    (ha : A.Nonempty) (hb : B.Nonempty) (dis : Disjoint A B) (un : A ∪ B = I)
    (ta : VT D A) (tb : VT D B) : ¬ Free R V := by
  apply triangle_of_quotient cover pair size o d vt reg cap high links
  rw [← un]
  exact fun od md => triangle_two_parts ha hb dis od md ta tb

end CH

#print axioms CH.lift_three
#print axioms CH.triangle_of_quotient
#print axioms CH.triangle_distributed_three
#print axioms CH.triangle_distributed_two_groups
