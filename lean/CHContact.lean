import CHPrime
import CHThreeBalance

/-!
# Three expanding parts with a condition only on missing outgoing contacts

For each vertex and part, either an outgoing edge enters the part, or the
incoming degree from that part is at most the order minus the internal degree.
A positive outgoing degree of any size is allowed.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {R : α → α → Prop} {V : Finset α} {I : Finset ι}
    {P : ι → Finset α} {m r : ℕ}

/-- Three equal expanding parts suffice if a vertex with no outgoing edge
to a part receives at most `m - r` edges from it. -/
theorem triangle_three_contact (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = m)
    (hr : 3 * r < m) (o : Oriented R V) (d : MinThird R V)
    (reg : ∀ i ∈ I, Reg R (P i) r) (expand : ∀ i ∈ I, Expands R (P i) r)
    (contact : ∀ v ∈ V, ∀ i ∈ I, (out R (P i) v).card = 0 →
      (out (flip R) (P i) v).card ≤ m - r)
    (order : I.card = 3) : ¬ Free R V := by
  have total : V.card = 3 * m := by
    rw [← cover, card_biUnion pair, sum_const_nat size, order]
  have sub : ∀ i ∈ I, P i ⊆ V := biUnion_subset.mp cover.subset
  intro f
  refine triangle_capped (card_pos.mp (by omega)) o d ?_ f
  intro v hv
  obtain ⟨i, hi, vi⟩ := mem_biUnion.mp (cover.symm ▸ hv : v ∈ I.biUnion P)
  obtain ⟨j, k, jk, others⟩ := card_eq_two.mp
    (show (I.erase i).card = 2 by rw [card_erase_of_mem hi, order])
  have hj : j ∈ I := (mem_erase.mp (show j ∈ I.erase i by simp [others])).2
  have hk : k ∈ I := (mem_erase.mp (show k ∈ I.erase i by simp [others])).2
  have split (Q : α → α → Prop) : (out Q V v).card =
      (out Q (P j) v).card + (out Q (P k) v).card + (out Q (P i) v).card := by
    have h : (out Q V v).card = ∑ t ∈ I, (out Q (P t) v).card := by
      unfold out
      simp only [filter_card_sum]
      rw [← cover, sum_biUnion pair]
    rw [h, ← I.sum_erase_add _ hi, others, sum_insert (by simp [jk]), sum_singleton]
  have bound (t : ι) (ht : t ∈ I) :
      (out (flip R) (P t) v).card + min (out R (P t) v).card (m - r) ≤ m - r := by
    by_cases z : (out R (P t) v).card = 0
    · have := contact v hv t ht z
      omega
    · have h := incoming_expand (sub t ht) o f (expand t ht) hv (Nat.pos_of_ne_zero z)
      rwa [size t ht] at h
  have deg := d v hv
  rw [split R, (reg i hi v vi).1] at deg
  have enough : m - r ≤ min (out R (P j) v).card (m - r) +
      min (out R (P k) v).card (m - r) := by omega
  have bj := bound j hj
  have bk := bound k hk
  rw [split (flip R), (reg i hi v vi).2]
  omega

/-- For transitive parts of the same prime order and degree, expansion
and the internal degree bound follow from transitivity and triangle-freeness. -/
theorem triangle_three_prime_contact (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = m)
    (pr : Nat.Prime m) (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) r)
    (contact : ∀ v ∈ V, ∀ i ∈ I, (out R (P i) v).card = 0 →
      (out (flip R) (P i) v).card ≤ m - r)
    (order : I.card = 3) : ¬ Free R V := by
  have sub : ∀ i ∈ I, P i ⊆ V := biUnion_subset.mp cover.subset
  have expand : ∀ i ∈ I, Expands R (P i) r := by
    intro i hi
    exact expands_prime (by rwa [size i hi]) (o.sub (sub i hi)) (vt i hi) (reg i hi)
  intro f
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < I.card by omega)
  have ne : (P i).Nonempty := card_pos.mp (by rw [size i hi]; exact pr.pos)
  have hr := vt_bound ne (o.sub (sub i hi)) (f.sub (sub i hi)) (vt i hi) (reg i hi)
  rw [size i hi] at hr
  exact triangle_three_contact cover pair size hr o d reg expand contact order f

end CH

#print axioms CH.triangle_three_contact
#print axioms CH.triangle_three_prime_contact
