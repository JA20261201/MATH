import CHParts

/-!
# Two degree obstructions in a directed triangle-free graph

The rows of two vertices with sufficiently large outdegrees into the
same set overlap. A common out-neighbor then restricts the indegrees of
both vertices from any other set.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {m r : ℕ}

/-- For an arc from `v` to `y`, no vertex of `X` can complete a triangle. -/
theorem avoid_arc (xs : X ⊆ V) (sx : X.card = m) (f : Free R V)
    {v y : α} (hv : v ∈ V) (hy : y ∈ V) (e : R v y) :
    (out (flip R) X v).card + (out R X y).card ≤ m := by
  have disj : Disjoint (out (flip R) X v) (out R X y) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨hxX, xv⟩ := mem_filter.mp hx
    exact f v hv y hy x (xs hxX) e (mem_filter.mp hx').2 xv
  have sub : out (flip R) X v ∪ out R X y ⊆ X :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [← card_union_of_disjoint disj, ← sx]
  exact card_le_card sub

/-- The two sets of out-neighbors in `Z` must overlap. At a shared vertex,
the two disjoint neighborhoods in X must also miss v. -/
theorem clash (xs : X ⊆ V) (ys : Y ⊆ V) (zs : Z ⊆ V) (sx : X.card = m)
    (sz : Z.card = m) (large : 4*r ≤ m+2) (hr : 3*r < m) (f : Free R V) {v y : α}
    (o : Oriented R V) (hv : v ∈ X) (hy : y ∈ Y) (miss : ¬ R v y) (a : m-r ≤ (out R Z v).card)
    (high : ∀ z ∈ out R Z v, m-2*r+1 ≤ (out R X z).card)
    (b : m-2*r+1 ≤ (out R Z y).card) (c : m-2*r+1 ≤ (out (flip R) X y).card)
    : False := by
  have disj : Disjoint (out R Z v) (out R Z y) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨hzZ, yz⟩ := mem_filter.mp hz'
    have di : Disjoint (out (flip R) X y) (out R X z) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨hxX, xy⟩ := mem_filter.mp hx
      exact f y (ys hy) z (zs hzZ) x (xs hxX) yz (mem_filter.mp hx').2 xy
    have bound : out (flip R) X y ∪ out R X z ⊆ X.erase v := by
      intro x hx
      rcases mem_union.mp hx with l | q
      · obtain ⟨hxX,xy⟩ := mem_filter.mp l
        exact mem_erase.mpr ⟨fun e => miss (e ▸ (show R x y from xy)), hxX⟩
      · obtain ⟨hxX,zx⟩ := mem_filter.mp q
        refine mem_erase.mpr ⟨?_,hxX⟩
        intro e
        subst x
        exact o v (xs hv) z (zs hzZ) (mem_filter.mp hz).2 zx
    have cap := card_le_card bound
    rw [card_union_of_disjoint di, card_erase_of_mem hv, sx] at cap
    have lower := high z hz
    omega
  have sub : out R Z v ∪ out R Z y ⊆ Z :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have cap := card_le_card sub
  rw [card_union_of_disjoint disj, sz] at cap
  omega

end CH

#print axioms CH.avoid_arc
#print axioms CH.clash
