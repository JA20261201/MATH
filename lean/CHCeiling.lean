import CHThreeBalance

/-!
# From upper bounds to lower bounds on cross-degrees

Fix a vertex in part j and an external target i. Its own part contributes
exactly the internal degree. The additional edges sent to the other parts,
excluding i and j, cannot exceed their combined allowance. When that
allowance is at most the required total excess, the vertex must send
at least the internal degree of i to i.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {R : α → α → Prop} {V : Finset α} {I : Finset ι} {P : ι → Finset α}

omit [DecidableEq ι] in
private lemma degree_over_parts (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (R : α → α → Prop) (v : α) :
    (out R V v).card = ∑ i ∈ I, (out R (P i) v).card := by
  unfold out
  simp only [filter_card_sum]
  rw [← cover, sum_biUnion pair]

/-- Upper bounds of the form rᵢ + h imply the matching lower bounds rᵢ
if the other targets together cannot absorb more than the total excess. -/
theorem lower_of_ceiling {r : ι → ℕ} {h : ℕ}
    (cover : I.biUnion P = V) (pair : (I : Set ι).PairwiseDisjoint P)
    (d : MinThird R V) (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (cap : ∀ i ∈ I, ∀ v ∈ V, (out R (P i) v).card ≤ r i + h)
    (budget : (∑ i ∈ I, r i) + (I.card - 2) * h ≤ (V.card + 2) / 3) :
    ∀ i ∈ I, ∀ v ∈ V, r i ≤ (out R (P i) v).card := by
  intro i hi v hv
  obtain ⟨j,hj,hv'⟩ := mem_biUnion.mp (cover.symm ▸ hv : v ∈ I.biUnion P)
  by_cases e : j = i
  · subst j
    exact (reg i hi v hv').1.ge
  have hj' : j ∈ I.erase i := mem_erase.mpr ⟨e, hj⟩
  let b := fun k => (out R (P k) v).card
  let J := (I.erase i).erase j
  have extra : (∑ k ∈ J, b k) ≤ (∑ k ∈ J, r k) + (I.card - 2) * h := by
    have upper : ∀ k ∈ J, b k ≤ r k + h :=
      fun k hk => cap k (mem_erase.mp (mem_erase.mp hk).2).2 v hv
    have hJ : J.card = I.card - 2 := by
      unfold J
      rw [card_erase_of_mem hj', card_erase_of_mem hi]
      omega
    have total := sum_le_sum upper
    rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), hJ] at total
    exact total
  have req : (V.card + 2) / 3 ≤ ∑ k ∈ I, b k := by
    have deg := d v hv
    rw [degree_over_parts cover pair] at deg
    change V.card ≤ 3 * ∑ k ∈ I, b k at deg
    omega
  have own : b j = r j := (reg j hj v hv').1
  rw [← I.sum_erase_add b hi, ← (I.erase i).sum_erase_add b hj', own] at req
  rw [← I.sum_erase_add r hi, ← (I.erase i).sum_erase_add r hj'] at budget
  change r i ≤ b i
  unfold J at extra
  omega

/-- Unequal parts are allowed. If all three remainders are one, the
upper allowance is one. If any remainder is two, the allowance is two. -/
theorem triangle_three_ceiling_general {r u : ι → ℕ}
    (cover : I.biUnion P = V) (pair : (I : Set ι).PairwiseDisjoint P)
    (size : ∀ i ∈ I, (P i).card = 3*r i + u i)
    (res : ∀ i ∈ I, 1 ≤ u i ∧ u i ≤ 2)
    (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (cap : ∀ i ∈ I, ∀ v ∈ V,
      (out R (P i) v).card ≤ r i + ((∑ k ∈ I, u k) + 2) / 3)
    (order : I.card = 3) : ¬ Free R V := by
  apply triangle_three_balanced cover pair size res o d vt reg _ order
  apply lower_of_ceiling cover pair d reg cap
  have n : V.card = 3 * (∑ i ∈ I, r i) + ∑ i ∈ I, u i := by
    rw [← cover, card_biUnion pair, sum_congr rfl size, sum_add_distrib]
    have triple (x : ℕ) : 3 * x = x + x + x := by omega
    simp only [triple, sum_add_distrib]
  rw [order, show (3 : ℕ) - 2 = 1 by decide, Nat.one_mul]
  omega

/-- Three equal parts of size 3r+1. No designated destinations
or conditions on arcs between pairs of large subsets are needed. -/
theorem triangle_three_ceiling {r : ℕ}
    (cover : I.biUnion P = V) (pair : (I : Set ι).PairwiseDisjoint P)
    (size : ∀ i ∈ I, (P i).card = 3*r + 1)
    (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) r)
    (cap : ∀ i ∈ I, ∀ v ∈ V, (out R (P i) v).card ≤ r + 1)
    (order : I.card = 3) : ¬ Free R V := by
  apply triangle_three_ceiling_general (r := fun _ => r) (u := fun _ => 1)
    cover pair size (by intros; decide) o d vt reg _ order
  simpa [order] using cap

end CH

#print axioms CH.lower_of_ceiling
#print axioms CH.triangle_three_ceiling_general
#print axioms CH.triangle_three_ceiling
