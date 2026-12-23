import CHParts

/-!
# A bound on every indegree in a triangle-free graph

For a vertex v let B be its out-neighborhood. Some x in B has at most
(|B|-1)/2 out-neighbors in B. Its remaining out-neighbors lie in the
boundary of B, which misses v and every in-neighbor of v.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V : Finset α}

private theorem small_out (ne : V.Nonempty) (o : Oriented R V) :
    ∃ x ∈ V, 2 * (out R V x).card + 1 ≤ V.card := by
  have balanced : ∃ x ∈ V, (out R V x).card ≤ (out (flip R) V x).card := by
    by_contra! high
    have sum : (∑ x ∈ V, (out R V x).card) = ∑ x ∈ V, (out (flip R) V x).card :=
      double_count V V R
    exact sum.not_gt (sum_lt_sum_of_nonempty ne high)
  obtain ⟨x,hx,h⟩ := balanced
  have di : Disjoint (out R V x) (out (flip R) V x) := by
    refine disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact o x hx y hy e (mem_filter.mp hy').2
  have no : x ∉ out R V x ∪ out (flip R) V x := by
    intro hit
    have loop : R x x := (mem_union.mp hit).elim
      (fun a => (mem_filter.mp a).2) (fun a => (mem_filter.mp a).2)
    exact o x hx x hx loop loop
  have cap : (insert x (out R V x ∪ out (flip R) V x)).card ≤ V.card :=
    card_le_card (insert_subset hx (union_subset (filter_subset _ _) (filter_subset _ _)))
  rw [card_insert_of_notMem no, card_union_of_disjoint di] at cap
  exact ⟨x,hx,by omega⟩

/-- Twice the indegree plus three is at most the order. -/
theorem indegree_slack {e : ℕ} (o : Oriented R V) (f : Free R V)
    (d : ∀ v ∈ V, V.card + e ≤ 3*(out R V v).card)
    {v : α} (hv : v ∈ V) : 2 * (out (flip R) V v).card + 3 + e ≤ V.card := by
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
  obtain ⟨x,hx,low⟩ := small_out (card_pos.mp (show 0 < B.card by omega)) (o.sub bv)
  have sub : out R V x ⊆ out R B x ∪ bd R V B := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    by_cases hit : y ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨hit,e⟩)
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨hy,Or.inr ⟨x,hx,e⟩⟩,hit⟩)
  have upper := (card_le_card sub).trans (card_union_le _ _)
  have dx := d x (bv hx)
  change 2 * A.card + 3 + e ≤ V.card
  omega

theorem indegree_half (o : Oriented R V) (f : Free R V) (d : MinThird R V)
    {v : α} (hv : v ∈ V) : 2 * (out (flip R) V v).card + 3 ≤ V.card :=
  indegree_slack (e := 0) o f d hv

/-- Equality in the averaging argument would give every vertex of the
out-neighborhood more successors than predecessors inside that set. -/
theorem indegree_strict (o : Oriented R V) (f : Free R V) (d : MinThird R V)
    (size : 3 < V.card) {v : α} (hv : v ∈ V) :
    2 * (out (flip R) V v).card + 3 < V.card := by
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
  have dv : V.card ≤ 3 * B.card := d v hv
  have pos := card_pos.mpr (show V.Nonempty from ⟨v,hv⟩)
  have bn : B.Nonempty := card_pos.mp (by omega)
  by_contra! bad
  change V.card ≤ 2 * A.card + 3 at bad
  have bound (x : α) (hx : x ∈ B) : B.card ≤ 2*(out R B x).card + 1 := by
    have sub : out R V x ⊆ out R B x ∪ bd R V B := by
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      by_cases hit : y ∈ B
      · exact mem_union_left _ (mem_filter.mpr ⟨hit,e⟩)
      exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨hy,Or.inr ⟨x,hx,e⟩⟩,hit⟩)
    have upper := (card_le_card sub).trans (card_union_le _ _)
    have dx := d x (bv hx)
    omega
  have db : MinThird R B := by
    intro x hx
    have := bound x hx
    omega
  have larger (x : α) (hx : x ∈ B) : (out (flip R) B x).card < (out R B x).card := by
    have := bound x hx
    have := indegree_half (o.sub bv) (f.sub bv) db hx
    omega
  exact (double_count B B R).not_gt (sum_lt_sum_of_nonempty bn larger)

end CH

#print axioms CH.indegree_slack

#print axioms CH.indegree_half
#print axioms CH.indegree_strict
