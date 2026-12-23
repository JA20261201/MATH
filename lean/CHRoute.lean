import CHBase

open Finset
open scoped Classical

namespace CH

/-- A fixed-point-free map on a finite set has a cycle of length two or three
if the mass of the source plus three times that of the target always exceeds
the total mass. -/
theorem short_route {ι : Type*} [DecidableEq ι] (I : Finset ι) (f : ι → ι) (m : ι → ℕ)
    (ne : I.Nonempty) (maps : ∀ i ∈ I, f i ∈ I) (moves : ∀ i ∈ I, f i ≠ i)
    (pos : ∀ i ∈ I, 0 < m i)
    (bound : ∀ i ∈ I, (∑ j ∈ I, m j) < m i + 3 * m (f i)) :
    (∃ i ∈ I, f (f i) = i) ∨ (∃ i ∈ I, f (f (f i)) = i) := by
  -- On a smallest nonempty invariant subset the map is a permutation.
  let F := I.powerset.filter fun A => A.Nonempty ∧ A.image f ⊆ A
  have hi : I ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ne, image_subset_iff.mpr maps⟩
  obtain ⟨C, hc, small⟩ := exists_min_image F card ⟨I,hi⟩
  obtain ⟨hc', nonempty, sub⟩ := mem_filter.mp hc
  have ci := mem_powerset.mp hc'
  have ic : C.image f ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.trans sub ci), nonempty.image f, image_subset_image sub⟩
  have eqC := eq_of_subset_of_card_le sub (small _ ic)
  have inj : Set.InjOn f ↑C := card_image_iff.mp (congrArg card eqC)
  have perm : (∑ i ∈ C, m (f i)) = ∑ i ∈ C, m i :=
    (sum_image (f := m) inj).symm.trans (congrArg (fun A => ∑ i ∈ A, m i) eqC)
  -- Summing around the permutation counts each mass four times.
  have hc4 : C.card < 4 := by
    have hsum : C.card * (∑ j ∈ I, m j) < 4 * (∑ j ∈ I, m j) := by
      calc
        _ = ∑ _i ∈ C, ∑ j ∈ I, m j := (sum_const_nat fun _ _ => rfl).symm
        _ < ∑ i ∈ C, (m i + 3 * m (f i)) :=
            sum_lt_sum_of_nonempty nonempty fun i hi => bound i (ci hi)
        _ = ∑ i ∈ C, (m i + (m (f i) + m (f i) + m (f i))) :=
            sum_congr rfl fun i _ => by omega
        _ = 4 * (∑ i ∈ C, m i) := by
            simp only [sum_add_distrib, perm]
            omega
        _ ≤ 4 * (∑ i ∈ I, m i) := Nat.mul_le_mul_left _ (sum_le_sum_of_subset ci)
    exact (Nat.mul_lt_mul_right (sum_pos pos ne)).mp hsum
  obtain ⟨x,hx⟩ := nonempty
  have step := image_subset_iff.mp sub
  have h1 := step x hx
  have h2 := step _ h1
  have h3 := step _ h2
  by_cases two : f (f x) = x
  · exact Or.inl ⟨x, ci hx, two⟩
  by_cases three : f (f (f x)) = x
  · exact Or.inr ⟨x, ci hx, three⟩
  -- A longer orbit would already supply four distinct points in C.
  have skip : f (f (f x)) ≠ f x := fun h => two (inj h2 hx h)
  have d : ({f (f (f x)), f (f x), f x, x} : Finset ι) ⊆ C := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> assumption
  have four : ({f (f (f x)), f (f x), f x, x} : Finset ι).card = 4 := by
    rw [card_insert_of_notMem (by simp [moves _ (ci h2), skip, three]),
        card_insert_of_notMem (by simp [moves _ (ci h1), two]),
        card_insert_of_notMem (by simp [moves x (ci hx)]), card_singleton]
  have := card_le_card d
  omega

#print axioms short_route

end CH
