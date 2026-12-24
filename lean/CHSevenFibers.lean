import CHQuotientSteps

/-!
# Separated pairs in a seven-vertex quotient

The quotient boundary accounts for two whole fibers. A separated pair
attaining the resulting upper bound consists of whole fibers when the
fibers have order four or five. Smaller pairs with disjoint supports
also obey a bound on the total number of fibers they meet.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.LexPartition

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X B C Q : Finset α} {P T : Finset (Finset α)} {r u : ℕ}

theorem seven_order (l : LexPartition R X P r u 1 2) : X.card = 7*(3+u) := by
  have cov : P.biUnion id = X := by
    apply Subset.antisymm
    · exact biUnion_subset.mpr fun J hj => (l.part J hj).1
    exact fun x hx => mem_biUnion.mpr (l.cover x hx)
  rw [← cov, l.union_size (Subset.rfl : P ⊆ P), l.order]

/-- Every nonempty separated pair leaves room for two full fibers. -/
theorem seven_size (l : LexPartition R X P r u 1 2)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty) :
    B.card + C.card ≤ 5*(3+u) := by
  obtain ⟨low,sub,_⟩ := l.lift_boundary bs cs gap nb nc rfl
  have := low.trans (card_le_card sub)
  have := gap_card bs cs gap
  have := l.seven_order
  omega

/-- If no fiber meets both sides, their supports form a separated pair
in the quotient, with at most five fibers in total. -/
theorem seven_support (l : LexPartition R X P r u 1 2)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (nm : ∀ J ∈ P, (B ∩ J).Nonempty → ¬ (C ∩ J).Nonempty) :
    ∃ S T, S ⊆ P ∧ T ⊆ P ∧ Gap (blockEdge R) S T ∧ B ⊆ S.biUnion id ∧
      C ⊆ T.biUnion id ∧ S.card + T.card ≤ 5 := by
  let S := P.filter (fun J => (B ∩ J).Nonempty)
  let T := P.filter (fun J => (C ∩ J).Nonempty)
  have sp : S ⊆ P := filter_subset _ _
  have tp : T ⊆ P := filter_subset _ _
  have bu : B ⊆ S.biUnion id := by
    intro b hb
    obtain ⟨J,hj,bj⟩ := l.cover b (bs hb)
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,b,mem_inter.mpr ⟨hb,bj⟩⟩,bj⟩
  have cu : C ⊆ T.biUnion id := by
    intro c hc
    obtain ⟨J,hj,cj⟩ := l.cover c (cs hc)
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,c,mem_inter.mpr ⟨hc,cj⟩⟩,cj⟩
  have st : Gap (blockEdge R) S T := by
    constructor
    · exact disjoint_left.mpr fun J sj tj =>
        nm J (sp sj) (mem_filter.mp sj).2 (mem_filter.mp tj).2
    intro J sj K tk jk
    obtain ⟨b,hb⟩ := (mem_filter.mp sj).2
    obtain ⟨c,hc⟩ := (mem_filter.mp tk).2
    exact gap.2 b (mem_inter.mp hb).1 c (mem_inter.mp hc).1
      ((l.cross J (sp sj) K (tp tk) jk.1 b (mem_inter.mp hb).2 c (mem_inter.mp hc).2).mpr jk)
  refine ⟨S,T,sp,tp,st,bu,cu,?_⟩
  obtain ⟨b,hb⟩ := nb
  obtain ⟨J,hj,_⟩ := mem_biUnion.mp (bu hb)
  obtain ⟨c,hc⟩ := nc
  obtain ⟨K,hk,_⟩ := mem_biUnion.mp (cu hc)
  have := gap_card sp tp st
  have := bd_card (blockEdge R) sp
  have := card_pos.mpr (show T.Nonempty from ⟨K,hk⟩)
  have := l.expands S sp ⟨J,hj⟩ (by omega)
  have := l.order
  omega

/-- At equality both sides contain every point of each fiber they meet. -/
theorem seven_fibers (l : LexPartition R X P r u 1 2)
    (o : Oriented R X) (f : Free R X) (lo : 1 ≤ u) (hi : u ≤ 2)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (eq : B.card + C.card = 5*(3+u)) :
    ∃ S T, S ⊆ P ∧ T ⊆ P ∧ Gap (blockEdge R) S T ∧ S.biUnion id = B ∧
      T.biUnion id = C ∧ B.card = S.card*(3+u) ∧ C.card = T.card*(3+u) := by
  have := l.degree
  have := l.seven_order
  have nm := (l.integral_steps o f (by omega) lo hi (by omega)
    bs cs gap nb nc (by omega)).1
  obtain ⟨S,T,sp,tp,st,bu,cu,lim⟩ := l.seven_support bs cs gap nb nc nm
  have su : (S.biUnion id).card = S.card*(3+u) := l.union_size sp
  have tu : (T.biUnion id).card = T.card*(3+u) := l.union_size tp
  have cap := Nat.mul_le_mul_right (3+u) lim
  rw [Nat.add_mul] at cap
  have := card_le_card bu
  have := card_le_card cu
  exact ⟨S,T,sp,tp,st,(eq_of_subset_of_card_le bu (by omega)).symm,
    (eq_of_subset_of_card_le cu (by omega)).symm, by omega, by omega⟩

/-- With fibers of size five, eleven vertices outside a union of fibers
leave at most ten vertices of that union untouched by outgoing edges.
The number of fibers in the union is unrestricted. -/
theorem avoid_three (l : LexPartition R X P r 2 1 2)
    (tp : T ⊆ P) (bs : B ⊆ X) (many : 11 ≤ B.card)
    (avoid : Disjoint B (T.biUnion id)) (qs : Q ⊆ T.biUnion id) (gap : Gap R B Q) :
    Q.card ≤ 10 := by
  by_contra! manyQ
  have qx : Q ⊆ X := qs.trans (biUnion_subset.mpr fun J hj => (l.part J (tp hj)).1)
  have nm : ∀ J ∈ P, (B ∩ J).Nonempty → ¬ (Q ∩ J).Nonempty := by
    rintro J hj ⟨b,hb⟩ ⟨q,hq⟩
    obtain ⟨K,hk,qk⟩ := mem_biUnion.mp (qs (mem_inter.mp hq).1)
    have eq : J = K := by
      by_contra ne
      exact disjoint_left.mp (l.disj J hj K (tp hk) ne) (mem_inter.mp hq).2 qk
    exact disjoint_left.mp avoid (mem_inter.mp hb).1
      (mem_biUnion.mpr ⟨J,eq.symm ▸ hk,(mem_inter.mp hb).2⟩)
  obtain ⟨S,U,sp,up,_,bu,qu,lim⟩ :=
    l.seven_support bs qx gap (card_pos.mp (by omega)) (card_pos.mp (by omega)) nm
  have left := (card_le_card bu).trans_eq (l.union_size sp)
  have right := (card_le_card qu).trans_eq (l.union_size up)
  omega

end CH.LexPartition

#print axioms CH.LexPartition.seven_order
#print axioms CH.LexPartition.seven_size
#print axioms CH.LexPartition.seven_support
#print axioms CH.LexPartition.seven_fibers
#print axioms CH.LexPartition.avoid_three
