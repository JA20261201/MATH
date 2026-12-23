import CHParts

/-!
# From a second-neighborhood witness to a directed triangle

The witness is an explicit input to the triangle implications below.
The degree identity uses only double counting and the integrality of degrees.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V : Finset α}

omit [DecidableEq α] in
/-- The sum of indegrees equals the sum of outdegrees. Opposite bounds
at the same integer threshold therefore force equality at every vertex. -/
theorem indegree_eq_of_cap (d : MinThird R V)
    (cap : ∀ v ∈ V, 3 * (out (flip R) V v).card ≤ 3 * ((V.card + 2) / 3)) :
    ∀ v ∈ V, (out (flip R) V v).card = (V.card + 2) / 3 := by
  classical
  let k := (V.card + 2) / 3
  let c := fun v => (out (flip R) V v).card
  have ub : ∀ v ∈ V, c v ≤ k := by
    intro v hv
    exact Nat.le_of_mul_le_mul_left (cap v hv) (by decide)
  have total : (∑ _ ∈ V, k) ≤ ∑ v ∈ V, c v := by
    calc
      _ ≤ ∑ v ∈ V, (out R V v).card := by
        refine sum_le_sum fun v hv => ?_
        have := d v hv
        unfold k
        omega
      _ = _ := double_count V V R
  intro v hv
  have rest : (∑ w ∈ V.erase v, c w) ≤ ∑ _ ∈ V.erase v, k :=
    sum_le_sum fun w hw => ub w (mem_erase.mp hw).2
  rw [← V.sum_erase_add (fun _ => k) hv, ← V.sum_erase_add c hv] at total
  change c v = k
  have := ub v hv
  omega

/-- The in-neighbors of v and its first and second out-boundaries
are pairwise disjoint, and all three sets omit v itself. -/
private lemma neighborhood_count (o : Oriented R V) (f : Free R V)
    {v : α} (hv : v ∈ V) :
    (bd R V {v}).card + (out (flip R) V v).card + (bd R V (reach R V {v})).card ≤
      V.card - 1 := by
  have step : ∀ x ∈ reach R V {v}, x = v ∨ R v x := by
    intro x hx
    rcases (mem_filter.mp hx).2 with h | ⟨w, hw, e⟩
    · exact Or.inl (mem_singleton.mp h)
    · rw [mem_singleton.mp hw] at e
      exact Or.inr e
  have gap : Gap R (reach R V {v}) (out (flip R) V v) := by
    constructor
    · refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨hxV, h⟩ := mem_filter.mp hx'
      rcases step x hx with rfl | e
      · exact o _ hxV _ hxV h h
      · exact o _ hv _ hxV e h
    · intro x hx y hy e
      obtain ⟨hyV, h⟩ := mem_filter.mp hy
      rcases step x hx with rfl | a
      · exact o _ hv _ hyV e h
      · exact f _ hv _ (mem_filter.mp hx).1 _ hyV a e h
  have h := gap_card (B := reach R V {v}) (C := out (flip R) V v)
    (filter_subset _ _) (filter_subset _ _) gap
  rw [← bd_card R (singleton_subset_iff.mpr hv), card_singleton] at h
  omega

/-- A second-neighborhood witness forces a triangle when both minimum
degrees are at least a third of the order. -/
theorem triangle_of_min_indegree (ne : V.Nonempty) (o : Oriented R V) (d : MinThird R V)
    (lo : ∀ v ∈ V, V.card ≤ 3 * (out (flip R) V v).card)
    (good : ∃ v ∈ V, (bd R V {v}).card ≤ (bd R V (reach R V {v})).card) :
    ¬ Free R V := by
  intro f
  obtain ⟨v, hv, witness⟩ := good
  have h := neighborhood_count o f hv
  have pos := card_pos.mpr ne
  have hi := lo v hv
  have ho := d v hv
  have first : (out R V v).card ≤ (bd R V {v}).card := by
    apply card_le_card
    intro x hx
    obtain ⟨hxV, e⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxV, Or.inr ⟨v, mem_singleton_self _, e⟩⟩, ?_⟩
    intro hxv
    rw [mem_singleton.mp hxv] at e
    exact o _ hv _ hv e e
  omega

/-- At the same rounded threshold, an upper bound on indegrees is
enough because the lower bound on outdegrees forces all indegrees up. -/
theorem triangle_of_indegree_cap (ne : V.Nonempty) (o : Oriented R V) (d : MinThird R V)
    (cap : ∀ v ∈ V, 3 * (out (flip R) V v).card ≤ 3 * ((V.card + 2) / 3))
    (good : ∃ v ∈ V, (bd R V {v}).card ≤ (bd R V (reach R V {v})).card) :
    ¬ Free R V := by
  apply triangle_of_min_indegree ne o d _ good
  intro v hv
  rw [indegree_eq_of_cap d cap v hv]
  omega

end CH

#print axioms CH.indegree_eq_of_cap
#print axioms CH.triangle_of_min_indegree
#print axioms CH.triangle_of_indegree_cap
