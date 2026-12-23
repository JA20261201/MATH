import CHInCap

/-!
# A second application of the local indegree bound

Every triangle-free oriented graph of order m ≥ 2 has minimum outdegree
at most (2m−3)/5. We use this inside each out-neighborhood and keep the
rounding slack from the original degree condition.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V : Finset α}

private theorem two_fifths (size : 1 < V.card) (o : Oriented R V) (f : Free R V) :
    ∃ x ∈ V, 5 * (out R V x).card + 3 ≤ 2 * V.card := by
  have ne := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨x,hx,lo⟩ := exists_min_image V (fun x => (out R V x).card) ne
  refine ⟨x,hx,?_⟩
  by_contra! bad
  have pos : V.card ≤ 3 * (out R V x).card := by
    by_contra! h
    have small : V.card ≤ 3 := by omega
    omega
  have deg : ∀ v ∈ V, V.card + (3*(out R V x).card - V.card) ≤ 3*(out R V v).card :=
    fun v hv => by have := lo v hv; omega
  have lt (v : α) (hv : v ∈ V) : (out (flip R) V v).card < (out R V v).card := by
    have := indegree_slack o f deg hv
    have := lo v hv
    omega
  exact (double_count V V R).not_gt (sum_lt_sum_of_nonempty ne lt)

/-- Apply the two-fifths estimate inside the out-neighborhood. -/
theorem indegree_fifteen {e : ℕ} (o : Oriented R V) (f : Free R V)
    (d : ∀ v ∈ V, V.card + e ≤ 3*(out R V v).card)
    (size : 3 < V.card) {v : α} (hv : v ∈ V) : 15 * (out (flip R) V v).card + 24 + 8*e ≤ 7*V.card := by
  let B := out R V v
  let A := out (flip R) V v
  have bv : B ⊆ V := filter_subset _ _
  have av : A ⊆ V := filter_subset _ _
  have nv : v ∉ A := by
    intro hit
    have e : R v v := (mem_filter.mp hit).2
    exact o v hv v hv e e
  have gap : Gap R B (insert v A) := by
    constructor
    · refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      rcases mem_insert.mp hx' with rfl | ha
      · exact o _ hv _ hv e e
      exact o v hv x hx e (mem_filter.mp ha).2
    · intro x hx y hy e
      obtain ⟨xv,vx⟩ := mem_filter.mp hx
      rcases mem_insert.mp hy with rfl | ha
      · exact o _ hv _ xv vx e
      exact f v hv x xv y (av ha) vx e (mem_filter.mp ha).2
  have cap := gap_card bv (insert_subset hv av) gap
  rw [card_insert_of_notMem nv] at cap
  have dv : V.card + e ≤ 3 * B.card := d v hv
  have pos := card_pos.mpr (show V.Nonempty from ⟨v,hv⟩)
  obtain ⟨x,hx,low⟩ := two_fifths (show 1 < B.card by omega) (o.sub bv) (f.sub bv)
  have sub : out R V x ⊆ out R B x ∪ bd R V B := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    by_cases hit : y ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨hit,e⟩)
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hy,Or.inr ⟨x,hx,e⟩⟩,hit⟩)
  have upper := (card_le_card sub).trans (card_union_le _ _)
  have dx := d x (bv hx)
  change 15 * A.card + 24 + 8*e ≤ 7*V.card
  omega

end CH

#print axioms CH.indegree_fifteen
