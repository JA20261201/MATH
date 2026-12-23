import CHBase
import Mathlib.Combinatorics.Hall.Finite

/-!
# Matching between two dense vertex sets

Apply Hall's theorem to the out-neighbors in A of each point of B.
One row suffices for a small family. A large family meets every column.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

/-- A relation between equal-sized finite sets has a perfect matching if
every row and every column misses at most r entries, with 2r below the size. -/
theorem dense_match {α : Type*} [DecidableEq α] {R : α → α → Prop} {A B : Finset α} {r : ℕ}
    (equal : A.card = B.card) (large : 2*r < A.card)
    (row : ∀ y ∈ B, A.card ≤ (out R A y).card + r)
    (col : ∀ z ∈ A, B.card ≤ (out (flip R) B z).card + r) :
    ∃ f : α → α, Set.InjOn f (↑B : Set α) ∧ ∀ y ∈ B, f y ∈ A ∧ R y (f y) := by
  let t := fun y : B => out R A y.val
  have hall (I : Finset B) : I.card ≤ (I.biUnion t).card := by
    by_cases small : I.card ≤ r
    · by_cases pos : 0 < I.card
      · obtain ⟨y,hy⟩ := card_pos.mp pos
        have s : out R A y.val ⊆ I.biUnion t := fun _ hz => mem_biUnion.mpr ⟨y,hy,hz⟩
        have a := card_le_card s
        have b := row y.val y.property
        omega
      omega
    let J := I.image Subtype.val
    have size : J.card = I.card := card_image_of_injective I Subtype.coe_injective
    have sub : J ⊆ B := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact i.property
    have all : A ⊆ I.biUnion t := by
      intro z hz
      have c := col z hz
      have cap : (J ∪ out (flip R) B z).card ≤ B.card :=
        card_le_card (union_subset sub (filter_subset _ _))
      have sum := card_union_add_card_inter J (out (flip R) B z)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (J ∩ out (flip R) B z).card by omega)
      obtain ⟨hy,ye⟩ := mem_inter.mp hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hz,(mem_filter.mp ye).2⟩⟩
    exact size.ge.trans ((card_le_card sub).trans (equal.ge.trans (card_le_card all)))
  obtain ⟨g,inj,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨fun y => if h : y ∈ B then g ⟨y,h⟩ else y, ?_, ?_⟩
  · intro x hx y hy eq
    simp only [dite_eq_left (show x ∈ B from hx), dite_eq_left (show y ∈ B from hy)] at eq
    exact congrArg Subtype.val (inj eq)
  · intro y hy
    simp only [dite_eq_left hy]
    exact mem_filter.mp (good ⟨y,hy⟩)

/-- Restriction to a subset cannot increase the number of missing entries. -/
private theorem restrict_misses {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {S T : Finset α} {r : ℕ} {x : α} (st : S ⊆ T)
    (h : T.card ≤ (out R T x).card + r) : S.card ≤ (out R S x).card + r := by
  have sub : S \ out R S x ⊆ T \ out R T x := by
    intro z hz
    obtain ⟨zs,miss⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨st zs, fun q => miss (mem_filter.mpr ⟨zs,(mem_filter.mp q).2⟩)⟩
  have bound := card_le_card sub
  have a := card_sdiff_add_card_eq_card (s := out R S x) (filter_subset _ S)
  have b := card_sdiff_add_card_eq_card (s := out R T x) (filter_subset _ T)
  omega

/-- If each admissible pair has combined cost at least L, the two sides
together pay for at least 2r+1 pairs, even when their sizes differ. -/
theorem dense_sum {α : Type*} [DecidableEq α] {R : α → α → Prop} {A B : Finset α} {r L : ℕ}
    (bigA : 2*r < A.card) (bigB : 2*r < B.card)
    (row : ∀ y ∈ B, A.card ≤ (out R A y).card + r)
    (col : ∀ z ∈ A, B.card ≤ (out (flip R) B z).card + r)
    (u w : α → ℕ) (cost : ∀ y ∈ B, ∀ z ∈ A, R y z → L ≤ u y + w z) :
    (2*r+1)*L ≤ (∑ y ∈ B, u y) + ∑ z ∈ A, w z := by
  obtain ⟨S,sa,cs⟩ := exists_subset_card_eq (show 2*r+1 ≤ A.card from bigA)
  obtain ⟨T,tb,ct⟩ := exists_subset_card_eq (show 2*r+1 ≤ B.card from bigB)
  obtain ⟨f,inj,good⟩ := dense_match (R := R) (r := r) (cs.trans ct.symm) (by omega)
    (fun y hy => restrict_misses sa (row y (tb hy)))
    (fun z hz => restrict_misses tb (col z (sa hz)))
  have sub : T.image f ⊆ A := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact sa (good y hy).1
  have bound := sum_le_sum (s := T) (fun y hy =>
    cost y (tb hy) (f y) (sa (good y hy).1) (good y hy).2)
  rw [sum_const_nat (fun _ _ => rfl), ct, sum_add_distrib, ← sum_image inj] at bound
  exact bound.trans (Nat.add_le_add (sum_le_sum_of_subset tb) (sum_le_sum_of_subset sub))

end CH

#print axioms CH.dense_match
#print axioms CH.dense_sum
