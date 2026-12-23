import CHParts

/-!
# Balancing incoming and outgoing degrees at a transitive partition

The number of outgoing edges into a part may vary from vertex to vertex.
For a vertex outside a part, the first two edges beyond the internal
degree of that part each reduce the bound on the incoming degree by one.
Summing this fact gives a bound that depends only on the part sizes.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    {R : α → α → Prop} {V X : Finset α} {I : Finset ι}
    {P : ι → Finset α} {r u : ι → ℕ}

/-- The strict cut estimate controls the incoming degree even when the
outgoing degree is much larger than the internal degree. -/
theorem balance_part {a t : ℕ} (size : X.card = 3*a+t) (res : 1 ≤ t ∧ t ≤ 3)
    (sub : X ⊆ V) (o : Oriented R V) (f : Free R V) (tx : VT R X) (gx : Reg R X a)
    {v : α} (hv : v ∈ V) (low : a ≤ (out R X v).card) :
    (out (flip R) X v).card + min ((out R X v).card - a) 2 ≤ a + t := by
  have gap : Gap R (out R X v) (out (flip R) X v) := by
    constructor
    · apply disjoint_left.mpr
      intro z hz hz'
      obtain ⟨h, e⟩ := mem_filter.mp hz
      exact o v hv z (sub h) e (mem_filter.mp hz').2
    · intro b hb c hc e
      obtain ⟨hbX, eb⟩ := mem_filter.mp hb
      obtain ⟨hcX, ec⟩ := mem_filter.mp hc
      exact f v hv b (sub hbX) c (sub hcX) eb e ec
  have bound := cut (B := out R X v) (C := out (flip R) X v)
    (o.sub sub) (f.sub sub) tx gx (filter_subset _ _) (filter_subset _ _) gap
  by_cases left : X.card < 2 * (out R X v).card + (out (flip R) X v).card
  · by_cases right : X.card < (out R X v).card + 2 * (out (flip R) X v).card
    · have := bound left right
      omega
    · omega
  · omega

omit [DecidableEq ι] in
private lemma sum_truncate (k : ℕ) (w : ι → ℕ) (I : Finset ι) :
    min (∑ j ∈ I, w j) k ≤ ∑ j ∈ I, min (w j) k := by
  by_cases h : ∃ j ∈ I, k ≤ w j
  · obtain ⟨j,hj,hw⟩ := h
    have h' := single_le_sum (s := I) (f := fun i => min (w i) k)
      (fun i _ => Nat.zero_le _) hj
    exact (min_le_right _ k).trans ((min_eq_right hw).symm.le.trans h')
  · apply (min_le_left _ k).trans
    refine sum_le_sum fun j hj => ?_
    exact le_min (le_refl _) (le_of_not_ge fun e => h ⟨j,hj,e⟩)

omit [DecidableEq ι] in
private lemma split_degree (cover : I.biUnion P = V) (pair : (I : Set ι).PairwiseDisjoint P)
    (R : α → α → Prop) (v : α) :
    (out R V v).card = ∑ i ∈ I, (out R (P i) v).card := by
  unfold out
  simp only [filter_card_sum]
  rw [← cover, sum_biUnion pair]

omit [DecidableEq ι] in
private lemma partition_size (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r i + u i) :
    V.card = 3 * (∑ i ∈ I, r i) + ∑ i ∈ I, u i := by
  rw [← cover, card_biUnion pair, sum_congr rfl size, sum_add_distrib]
  have triple (a : ℕ) : 3 * a = a + a + a := by omega
  simp only [triple, sum_add_distrib]

/-- At any vertex in part i, the incoming degree plus the remainder
of i and up to two units of total excess outgoing degree is bounded. -/
theorem balance_local (cover : I.biUnion P = V) (pair : (I : Set ι).PairwiseDisjoint P)
    (size : ∀ i ∈ I, (P i).card = 3*r i + u i)
    (res : ∀ i ∈ I, 1 ≤ u i ∧ u i ≤ 3)
    (o : Oriented R V) (vt : ∀ i ∈ I, VT R (P i))
    (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (low : ∀ i ∈ I, ∀ v ∈ V, r i ≤ (out R (P i) v).card)
    (free : Free R V) {i : ι} (hi : i ∈ I) {v : α} (hv : v ∈ P i) :
    (out (flip R) V v).card + u i + min ((out R V v).card - ∑ j ∈ I, r j) 2 ≤
      (∑ j ∈ I, r j) + ∑ j ∈ I, u j := by
  let b := fun j => (out R (P j) v).card
  let c := fun j => (out (flip R) (P j) v).card
  let w := fun j => b j - r j
  have sub : ∀ j ∈ I, P j ⊆ V := biUnion_subset.mp cover.subset
  have hv' := sub i hi hv
  have hs : ∀ j ∈ I.erase i, c j + min (w j) 2 ≤ r j + u j := by
    intro j hj
    have h := (mem_erase.mp hj).2
    exact balance_part (size j h) (res j h) (sub j h) o free (vt j h)
      (reg j h) hv' (low j h v hv')
  have sum := sum_le_sum hs
  rw [sum_add_distrib, sum_add_distrib] at sum
  have bi : b i = r i := (reg i hi v hv).1
  have ci : c i = r i := (reg i hi v hv).2
  have wi : min (w i) 2 = 0 := by simp [w, bi]
  have total : (out R V v).card = (∑ j ∈ I, r j) + ∑ j ∈ I, w j := by
    rw [split_degree cover pair, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    exact (Nat.add_sub_of_le (low j hj v hv')).symm
  have hh := sum_truncate 2 w I
  have hc := I.sum_erase_add c hi
  have hw := I.sum_erase_add (fun j => min (w j) 2) hi
  have hr := I.sum_erase_add r hi
  have hu := I.sum_erase_add u hi
  rw [total, split_degree cover pair (flip R)]
  change (∑ j ∈ I, c j) + _ + _ ≤ _
  omega

/-- For any number of parts, if the minimum degree threshold exceeds
the sum of the internal degrees by at most two, the full difference
is subtracted from the upper bound on the indegree. -/
theorem balance_bound (cover : I.biUnion P = V) (pair : (I : Set ι).PairwiseDisjoint P)
    (size : ∀ i ∈ I, (P i).card = 3*r i + u i)
    (res : ∀ i ∈ I, 1 ≤ u i ∧ u i ≤ 3)
    (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (low : ∀ i ∈ I, ∀ v ∈ V, r i ≤ (out R (P i) v).card)
    (limit : (V.card + 2) / 3 ≤ (∑ j ∈ I, r j) + 2)
    (free : Free R V) {i : ι} (hi : i ∈ I) {v : α} (hv : v ∈ P i) :
    (out (flip R) V v).card + u i + ((V.card + 2) / 3 - ∑ j ∈ I, r j) ≤
      (∑ j ∈ I, r j) + ∑ j ∈ I, u j := by
  have localBound := balance_local cover pair size res o vt reg low free hi hv
  have deg := d v (biUnion_subset.mp cover.subset i hi hv)
  omega

/-- Three parts of orders 3rᵢ + 1 or 3rᵢ + 2. Each part may have a
different size and the edges from a vertex may be distributed arbitrarily
above the given lower bounds. -/
theorem balance_three (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r i + u i)
    (res : ∀ i ∈ I, 1 ≤ u i ∧ u i ≤ 2) (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (low : ∀ i ∈ I, ∀ v ∈ V, r i ≤ (out R (P i) v).card)
    (order : I.card = 3) (free : Free R V) :
    ∀ v ∈ V, 3 * (out (flip R) V v).card ≤ 3 * ((V.card + 2) / 3) := by
  intro v hv
  obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp (cover.symm ▸ hv : v ∈ I.biUnion P)
  have rs : ∀ j ∈ I, 1 ≤ u j ∧ u j ≤ 3 := fun j hj =>
    ⟨(res j hj).1, (res j hj).2.trans (by decide)⟩
  have m := partition_size cover pair size
  have ui := res i hi
  have other : (∑ j ∈ I.erase i, u j) ≤ 4 := by
    have h := sum_le_sum (s := I.erase i) (fun j hj => (res j (mem_erase.mp hj).2).2)
    rw [sum_const_nat (fun _ _ => rfl), card_erase_of_mem hi, order] at h
    exact h
  have total := I.sum_erase_add u hi
  have lim : (V.card + 2) / 3 ≤ (∑ j ∈ I, r j) + 2 := by omega
  have bound := balance_bound cover pair size rs o d vt reg low lim free hi hv'
  omega

/-- The same conclusion holds for up to five units of total remainder. -/
theorem balance_small (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r i + u i)
    (res : ∀ i ∈ I, 1 ≤ u i ∧ u i ≤ 3) (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (low : ∀ i ∈ I, ∀ v ∈ V, r i ≤ (out R (P i) v).card)
    (small : (∑ i ∈ I, u i) ≤ 5) (free : Free R V) :
    ∀ v ∈ V, 3 * (out (flip R) V v).card ≤ 3 * ((V.card + 2) / 3) := by
  intro v hv
  obtain ⟨i,hi,hv'⟩ := mem_biUnion.mp (cover.symm ▸ hv : v ∈ I.biUnion P)
  have m := partition_size cover pair size
  have ui := res i hi
  have lim : (V.card + 2) / 3 ≤ (∑ j ∈ I, r j) + 2 := by omega
  have bound := balance_bound cover pair size res o d vt reg low lim free hi hv'
  omega

/-- One unit of remainder per part, for any partition into at most five parts. -/
theorem balance_five (cover : I.biUnion P = V)
    (pair : (I : Set ι).PairwiseDisjoint P) (size : ∀ i ∈ I, (P i).card = 3*r i + 1)
    (o : Oriented R V) (d : MinThird R V)
    (vt : ∀ i ∈ I, VT R (P i)) (reg : ∀ i ∈ I, Reg R (P i) (r i))
    (low : ∀ i ∈ I, ∀ v ∈ V, r i ≤ (out R (P i) v).card)
    (order : I.card ≤ 5) (free : Free R V) :
    ∀ v ∈ V, 3 * (out (flip R) V v).card ≤ 3 * ((V.card + 2) / 3) :=
  balance_small (u := fun _ => 1) cover pair size (by intros; decide) o d vt reg low
    (by simpa using order) free

end CH

#print axioms CH.balance_part
#print axioms CH.balance_local
#print axioms CH.balance_bound
#print axioms CH.balance_three
#print axioms CH.balance_small
#print axioms CH.balance_five
