import CHBase

/-!
# From singleton counterexamples to set counterexamples

Minimize the number of vertices plus the number of arcs. For a fixed nonempty
proper set S in this minimal graph we grow T inside its boundary. Deleting
arcs leaving S except those going to T produces a vertex whose second
neighborhood is at least as large as its first. Its lost neighbors extend T.

We track the size of S ∪ reach(T). Measuring closed neighborhoods allows
the change of this size to be bounded by a single union/intersection count.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH
namespace Reduction

variable {α : Type*} [DecidableEq α] {V S T U : Finset α} {R G : α → α → Prop}

private def small (R : α → α → Prop) (V S : Finset α) : Prop :=
  (bd R V (reach R V S)).card < (bd R V S).card

private theorem small_iff (s : S ⊆ V) :
    small R V S ↔ (reach R V (reach R V S)).card + S.card < 2 * (reach R V S).card := by
  have h := bd_card R s
  have k := bd_card (S := reach R V S) R (filter_subset _ V)
  unfold small
  omega

private def arcs (R : α → α → Prop) (V : Finset α) : Finset (α × α) :=
  (V ×ˢ V).filter (fun p => R p.1 p.2)

private structure Minimal (R : α → α → Prop) (V : Finset α) : Prop where
  ne : V.Nonempty
  orient : Oriented R V
  bad : ∀ v ∈ V, small R V {v}
  lower : ∀ (W : Finset α) (G : α → α → Prop), W.Nonempty → Oriented G W →
    W.card + (arcs G W).card < V.card + (arcs R V).card → ¬ ∀ v ∈ W, small G W {v}

private theorem pick_minimal (ne : V.Nonempty) (o : Oriented R V)
    (bad : ∀ v ∈ V, small R V {v}) :
    ∃ (W : Finset α) (G : α → α → Prop), Minimal G W := by
  let P := fun n : ℕ => ∃ (W : Finset α) (G : α → α → Prop), W.Nonempty ∧ Oriented G W ∧
    (∀ v ∈ W, small G W {v}) ∧ W.card + (arcs G W).card = n
  have ex : ∃ n, P n := ⟨_, V, R, ne, o, bad, rfl⟩
  obtain ⟨W,G,nW,oG,bG,e⟩ := Nat.find_spec ex
  refine ⟨W, G, nW, oG, bG, ?_⟩
  intro U H nU oH lt bH
  exact Nat.find_min ex (lt.trans_eq e) ⟨U, H, nU, oH, bH, rfl⟩

private theorem Minimal.boundary (m : Minimal R V) (s : S ⊆ V) (ns : S.Nonempty)
    (ps : S ≠ V) : (bd R V S).Nonempty := by
  by_contra empty
  have ac : arcs R S ⊆ arcs R V := by
    intro p hp
    obtain ⟨h, e⟩ := mem_filter.mp hp
    obtain ⟨a, b⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨s a, s b⟩, e⟩
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨s, ps⟩)
  apply m.lower S R ns (m.orient.sub s) (Nat.add_lt_add_of_lt_of_le lt (card_le_card ac))
  have stay : reach R V S ⊆ S := by
    intro w hw
    by_contra wn
    exact empty ⟨w, mem_sdiff.mpr ⟨hw, wn⟩⟩
  have eq : ∀ A ⊆ S, reach R S A = reach R V A := by
    intro A ha
    ext w
    constructor
    · intro hw
      exact mem_filter.mpr ⟨s (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩
    · intro hw
      exact mem_filter.mpr ⟨stay (reach_mono R V ha hw), (mem_filter.mp hw).2⟩
  intro v hv
  have vs : {v} ⊆ S := singleton_subset_iff.mpr hv
  rw [small_iff vs, eq _ vs, eq _ ((reach_mono R V vs).trans stay)]
  exact (small_iff (vs.trans s)).mp (m.bad v (s hv))

/-- Keep every arc except those that leave S and miss T. -/
private def trim (R : α → α → Prop) (S T : Finset α) (x y : α) : Prop :=
  R x y ∧ (x ∈ S → y ∈ S ∪ T)

private theorem Minimal.witness (m : Minimal R V) (s : S ⊆ V) (t : T ⊂ bd R V S) :
    ∃ v ∈ V, ¬ small (trim R S T) V {v} := by
  obtain ⟨w, hw, wn⟩ := exists_of_ssubset t
  obtain ⟨hw, ws⟩ := mem_sdiff.mp hw
  obtain ⟨wv, hw⟩ := mem_filter.mp hw
  obtain ⟨x, hx, e⟩ := hw.resolve_left ws
  have ac : arcs (trim R S T) V ⊆ arcs R V := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
  have lt : arcs (trim R S T) V ⊂ arcs R V := by
    refine (ssubset_iff_of_subset ac).mpr ⟨(x,w), ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨s hx, wv⟩, e⟩
    · intro hp
      exact (mem_union.mp ((mem_filter.mp hp).2.2 hx)).elim ws wn
  have og : Oriented (trim R S T) V :=
    fun a ha b hb e f => m.orient a ha b hb e.1 f.1
  by_contra no
  apply m.lower V _ m.ne og (Nat.add_lt_add_left (card_lt_card lt) _)
  intro v hv
  by_contra h
  exact no ⟨v,hv,h⟩

private theorem trimmed_sub :
    reach (trim R T V) U S ⊆ reach R U S := by
  intro w hw
  obtain ⟨h, g⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨h, g.imp_right ?_⟩
  rintro ⟨x, hx, e⟩
  exact ⟨x,hx,e.1⟩

private theorem trimmed_stay (s : U ⊆ S ∪ T) :
    reach (trim R S T) V U ⊆ S ∪ reach R V T := by
  intro w hw
  obtain ⟨wv, h⟩ := mem_filter.mp hw
  have inc : w ∈ S ∪ T → w ∈ S ∪ reach R V T := by
    intro hw
    refine mem_union.mpr ((mem_union.mp hw).imp_right (fun wt => ?_))
    exact mem_filter.mpr ⟨wv, Or.inl wt⟩
  rcases h with h | ⟨x,hx,e⟩
  · exact inc (s h)
  rcases mem_union.mp (s hx) with xs | xt
  · exact inc (e.2 xs)
  · exact mem_union_right _ (mem_filter.mpr ⟨wv, Or.inr ⟨x,xt,e.1⟩⟩)

private theorem reach_union_sub :
    reach R V (S ∪ T) ⊆ reach R V S ∪ reach R V T := by
  intro w hw
  obtain ⟨wv, h⟩ := mem_filter.mp hw
  rcases h with h | ⟨x,hx,e⟩
  · rcases mem_union.mp h with ws | wt
    · exact mem_union_left _ (mem_filter.mpr ⟨wv, Or.inl ws⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨wv, Or.inl wt⟩)
  rcases mem_union.mp hx with xs | xt
  · exact mem_union_left _ (mem_filter.mpr ⟨wv, Or.inr ⟨x,xs,e⟩⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨wv, Or.inr ⟨x,xt,e⟩⟩)

/-- The increment of the potential is strictly less than twice the number
of vertices added to T. The lost first neighbors are precisely these vertices. -/
private theorem Minimal.extend (m : Minimal R V) (s : S ⊆ V) (t : T ⊂ bd R V S) :
    ∃ U ⊆ bd R V S, T.card < U.card ∧
      (S ∪ reach R V U).card + 2 * T.card < (S ∪ reach R V T).card + 2 * U.card := by
  obtain ⟨v, hv, good⟩ := m.witness s t
  let G := trim R S T
  let A := reach G V {v}
  let B := reach R V {v}
  let Q := B \ A
  have ab : A ⊆ B := trimmed_sub
  have second : reach G V A ⊆ reach R V B := trimmed_sub.trans (reach_mono R V ab)
  have vs : {v} ⊆ V := singleton_subset_iff.mpr hv
  have bad : (reach R V B).card + ({v} : Finset α).card < 2 * B.card :=
    (small_iff vs).mp (m.bad v hv)
  have improved : 2 * A.card ≤ (reach G V A).card + ({v} : Finset α).card :=
    le_of_not_gt (fun h => good ((small_iff vs).mpr h))
  have lt : A.card < B.card := by
    have h := card_le_card second
    omega
  have lost : ∀ w ∈ Q, v ∈ S ∧ w ∉ S ∪ T ∧ R v w := by
    intro w hw
    obtain ⟨wb,wa⟩ := mem_sdiff.mp hw
    obtain ⟨wv, edge⟩ := mem_filter.mp wb
    rcases edge with wv' | ⟨x,hx,e⟩
    · exact (wa (mem_filter.mpr ⟨wv,Or.inl wv'⟩)).elim
    have eq := mem_singleton.mp hx
    subst x
    have no : ¬ (v ∈ S → w ∈ S ∪ T) := by
      intro h
      exact wa (mem_filter.mpr ⟨wv, Or.inr ⟨v,mem_singleton_self _,e,h⟩⟩)
    exact ⟨by by_contra h; exact no (fun a => (h a).elim), fun h => no (fun _ => h), e⟩
  have qcard : Q.card + A.card = B.card := card_sdiff_add_card_eq_card ab
  have qpos : 0 < Q.card := by omega
  obtain ⟨w, hw⟩ := card_pos.mp qpos
  have vs' : v ∈ S := (lost w hw).1
  have qs : Q ⊆ bd R V S := by
    intro z hz
    obtain ⟨_,hn,e⟩ := lost z hz
    have zv : z ∈ V := (mem_filter.mp (mem_sdiff.mp hz).1).1
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨zv, Or.inr ⟨v,vs',e⟩⟩,
      fun h => hn (mem_union_left _ h)⟩
  have dq : Disjoint T Q := disjoint_left.mpr fun z hz h =>
    (lost z h).2.1 (mem_union_right _ hz)
  have ast : A ⊆ S ∪ T := by
    intro z hz
    rcases (mem_filter.mp hz).2 with h | ⟨x,hx,e⟩
    · exact mem_union_left _ (singleton_subset_iff.mpr vs' h)
    exact e.2 (singleton_subset_iff.mpr vs' hx)
  have inside : reach G V A ⊆ (S ∪ reach R V T) ∩ reach R V B :=
    subset_inter (trimmed_stay ast) second
  have outside : S ∪ reach R V (T ∪ Q) ⊆ (S ∪ reach R V T) ∪ reach R V B := by
    rw [union_assoc]
    exact union_subset_union (Subset.refl _) (reach_union_sub.trans
      (union_subset_union (Subset.refl _) (reach_mono R V (sdiff_subset : Q ⊆ B))))
  refine ⟨T ∪ Q, union_subset t.1 qs, ?_, ?_⟩
  · rw [card_union_of_disjoint dq]
    omega
  rw [card_union_of_disjoint dq]
  have i := card_le_card inside
  have u := card_le_card outside
  have c := card_union_add_card_inter (S ∪ reach R V T) (reach R V B)
  omega

private theorem Minimal.all_sets (m : Minimal R V) (s : S ⊆ V) (ns : S.Nonempty)
    (ps : S ≠ V) : small R V S := by
  let E := bd R V S
  have en : E.Nonempty := m.boundary s ns ps
  let P := fun T : Finset α =>
    T = ∅ ∨ (S ∪ reach R V T).card < S.card + 2 * T.card
  have init : (E.powerset.filter P).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), Or.inl rfl⟩⟩
  obtain ⟨T,ht,top⟩ := exists_max_image _ Finset.card init
  obtain ⟨te, pt⟩ := mem_filter.mp ht
  have bound : (S ∪ reach R V T).card ≤ S.card + 2 * T.card := by
    rcases pt with rfl | h
    · simp [reach]
    exact h.le
  have eq : T = E := by
    by_contra h
    have strict : T ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp te,h⟩
    obtain ⟨U,su,lt,inc⟩ := m.extend s strict
    have pu : P U := Or.inr (by omega)
    exact (top U (mem_filter.mpr ⟨mem_powerset.mpr su,pu⟩)).not_gt lt
  rw [eq] at pt
  have strict : (S ∪ reach R V E).card < S.card + 2 * E.card :=
    pt.resolve_left (ne_empty_iff_nonempty.mpr en)
  have cover : reach R V S = S ∪ E := (union_sdiff_of_subset (sub_reach R s)).symm
  have ev : E ⊆ V := sdiff_subset.trans (filter_subset _ V)
  have first : reach R V S ⊆ S ∪ reach R V E := by
    rw [cover]
    exact union_subset_union (Subset.refl _) (sub_reach R ev)
  have second : reach R V (reach R V S) ⊆ S ∪ reach R V E := by
    rw [cover]
    exact reach_union_sub.trans (union_subset first subset_union_right)
  have count : E.card + S.card = (reach R V S).card := bd_card R s
  have le := card_le_card second
  rw [small_iff s]
  omega

private theorem Minimal.two (m : Minimal R V) : 2 ≤ V.card := by
  obtain ⟨v,hv⟩ := m.ne
  have vs : {v} ⊆ V := singleton_subset_iff.mpr hv
  have first := bd_card R vs
  have le : (reach R V {v}).card ≤ V.card := card_le_card (filter_subset _ V)
  have bad := m.bad v hv
  unfold small at bad
  rw [card_singleton] at first
  omega

end Reduction

open Reduction

/-- A counterexample to the second neighborhood conjecture yields one in
which every nonempty proper set has a smaller second than first boundary. -/
theorem snc_reduction {α : Type*} [DecidableEq α] {V : Finset α} {R : α → α → Prop}
    (ne : V.Nonempty) (o : Oriented R V)
    (bad : ∀ v ∈ V, (bd R V (reach R V {v})).card < (bd R V {v}).card) :
    ∃ (W : Finset α) (G : α → α → Prop), W.Nonempty ∧ Oriented G W ∧
      (∀ S ⊆ W, S.Nonempty → S ≠ W →
        (bd G W (reach G W S)).card < (bd G W S).card) ∧ 2 ≤ W.card := by
  obtain ⟨W, G, m⟩ := pick_minimal ne o bad
  exact ⟨W, G, m.ne, m.orient, fun _ s ns ps => m.all_sets s ns ps, m.two⟩

#print axioms CH.snc_reduction
end CH
