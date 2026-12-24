import CHSmallQuotient
import CHDenseThird

/-!
# Integral bounds from the quotient

The blocks meeting the first side have a full quotient boundary of
unoccupied blocks. A mixed block would require an additional internal
boundary. Above eleven sixteenths coverage this rules out mixing and
allows rounding each side up to whole blocks.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X B C D E J : Finset α} {P S : Finset (Finset α)} {r u a k : ℕ}

namespace LexPartition

private theorem union_size (l : LexPartition R X P r u a k) (s : S ⊆ P) :
    (S.biUnion id).card = S.card * (3*a+u) := by
  have dis : (↑S : Set (Finset α)).PairwiseDisjoint id :=
    fun A ha B hb ne => l.disj A (s ha) B (s hb) ne
  rw [card_biUnion dis]
  exact sum_const_nat fun A ha => (l.part A (s ha)).2.1

/-- Even if every block is reached, the predecessors of a block containing
a point of the second side all lie outside the first support. -/
private theorem lift_boundary (l : LexPartition R X P r u a k)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (support : S = P.filter (fun J => (B ∩ J).Nonempty)) :
    let W := (bd (blockEdge R) P S).biUnion id
    k*(3*a+u) ≤ W.card ∧ W ⊆ bd R X B ∧ Disjoint (S.biUnion id) W := by
  have sp : S ⊆ P := by rw [support]; exact filter_subset _ _
  have touch (J : Finset α) (hj : J ∈ S) : (B ∩ J).Nonempty := by
    rw [support] at hj
    exact (mem_filter.mp hj).2
  have sn : S.Nonempty := by
    obtain ⟨b,hb⟩ := nb
    obtain ⟨J,hj,bj⟩ := l.cover b (bs hb)
    rw [support]
    exact ⟨J,mem_filter.mpr ⟨hj,b,mem_inter.mpr ⟨hb,bj⟩⟩⟩
  let T := bd (blockEdge R) P S
  have tp : T ⊆ P := sdiff_subset.trans (filter_subset _ _)
  have lower : k ≤ T.card := by
    by_cases few : (reach (blockEdge R) P S).card < P.card
    · exact l.expands S sp sn few
    obtain ⟨c,hc⟩ := nc
    obtain ⟨J,hj,cj⟩ := l.cover c (cs hc)
    have dis : Disjoint S (out (flip (blockEdge R)) P J) := by
      refine disjoint_left.mpr fun A ha he => ?_
      obtain ⟨b,hb⟩ := touch A ha
      have edge : blockEdge R A J := (mem_filter.mp he).2
      exact gap.2 b (mem_inter.mp hb).1 c hc
        ((l.cross A (sp ha) J hj edge.1 b (mem_inter.mp hb).2 c cj).mpr edge)
    have h := card_le_card (union_subset sp (show out (flip (blockEdge R)) P J ⊆ P from
      filter_subset _ _))
    rw [card_union_of_disjoint dis,(l.regular J hj).2] at h
    unfold T
    have := bd_card (blockEdge R) sp
    omega
  refine ⟨?_,?_,?_⟩
  · exact (Nat.mul_le_mul_right _ lower).trans_eq (l.union_size tp).symm
  · intro x hx
    obtain ⟨J,hj,xj⟩ := mem_biUnion.mp hx
    obtain ⟨reachJ,miss⟩ := mem_sdiff.mp hj
    obtain ⟨hjp,hit⟩ := mem_filter.mp reachJ
    obtain ⟨K,hk,edge⟩ := hit.resolve_left miss
    obtain ⟨b,hb⟩ := touch K hk
    have bx := (l.cross K (sp hk) J hjp edge.1 b (mem_inter.mp hb).2 x xj).mpr edge
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(l.part J hjp).1 xj,
      .inr ⟨b,(mem_inter.mp hb).1,bx⟩⟩,fun xb => miss ?_⟩
    rw [support]
    exact mem_filter.mpr ⟨hjp,x,mem_inter.mpr ⟨xb,xj⟩⟩
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨J,hj,xj⟩ := mem_biUnion.mp hx
  obtain ⟨K,hk,xk⟩ := mem_biUnion.mp hy
  exact disjoint_left.mp (l.disj J (sp hj) K (tp hk) (fun eq =>
    (mem_sdiff.mp hk).2 (eq ▸ hj))) xj xk

private theorem mixed_cost (l : LexPartition R X P r u a k)
    (o : Oriented R X) (f : Free R X) (size : X.card = 3*r+u)
    (lo : 1 ≤ u) (hi : u ≤ 2)
    (gap : Gap R B C) (hj : J ∈ P) (bj : (B ∩ J).Nonempty) (cj : (C ∩ J).Nonempty) :
    5*X.card ≤ 16*(k*(3*a+u)+(bd R J (B ∩ J)).card) ∨
    r ≤ k*(3*a+u)+(bd R J (B ∩ J)).card := by
  obtain ⟨jx,jh,jt,jg⟩ := l.part J hj
  have inner : (reach R J (B ∩ J)).card < J.card := by
    obtain ⟨c,hc⟩ := cj
    apply card_lt_card
    refine ⟨filter_subset _ _,fun full => ?_⟩
    rcases (mem_filter.mp (full (mem_inter.mp hc).2)).2 with h|⟨x,hx,xc⟩
    · exact disjoint_left.mp gap.1 (mem_inter.mp h).1 (mem_inter.mp hc).1
    exact gap.2 x (mem_inter.mp hx).1 c (mem_inter.mp hc).1 xc
  have degree := l.degree
  have hk : 3*a+u ≤ k*(3*a+u) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (3*a+u) (show 1 ≤ k from l.outer_pos)
  have pos := l.inner_pos
  by_cases dense : 4*J.card ≤ 15*a
  · have := expands_quarter (o.sub jx) (f.sub jx) jt jg dense _ inter_subset_right bj inner
    exact .inl (by omega)
  have := inner_expand_sharp (o.sub jx) (f.sub jx) jt jg (by omega) (by omega)
    inter_subset_right bj inner
  exact .inr (by omega)

/-- A separated pair above the threshold occupies disjoint collections
of blocks and can be rounded up to complementary integral steps. -/
theorem integral_steps (l : LexPartition R X P r u a k)
    (o : Oriented R X) (f : Free R X) (size : X.card = 3*r+u)
    (lo : 1 ≤ u) (hi : u ≤ 2) (large : 5*X.card ≤ 16*r ∨ X.card < B.card+C.card+r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : 11*X.card < 16*(B.card+C.card)) :
    (∀ J ∈ P, (B ∩ J).Nonempty → ¬ (C ∩ J).Nonempty) ∧
    (∃ i, 1 ≤ i ∧ i ≤ 2*k ∧ B.card ≤ i*(3*a+u) ∧ C.card ≤ (2*k+1-i)*(3*a+u)) := by
  let S := P.filter (fun J => (B ∩ J).Nonempty)
  let U := S.biUnion id
  let W := (bd (blockEdge R) P S).biUnion id
  have sp : S ⊆ P := filter_subset _ _
  have ux : U ⊆ X := biUnion_subset.mpr fun J hj => (l.part J (sp hj)).1
  have bu : B ⊆ U := by
    intro b hb
    obtain ⟨J,hj,bj⟩ := l.cover b (bs hb)
    exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,b,mem_inter.mpr ⟨hb,bj⟩⟩,bj⟩
  obtain ⟨lw,wb,uw⟩ := l.lift_boundary bs cs gap nb nc (S := S) rfl
  change k*(3*a+u) ≤ W.card at lw
  have nm : ∀ J ∈ P, (B ∩ J).Nonempty → ¬ (C ∩ J).Nonempty := by
    intro J hj bj cj
    have ju : J ⊆ U := fun _ hx => mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,bj⟩,hx⟩
    have mix := l.mixed_cost o f size lo hi gap hj bj cj
    have ib : bd R J (B ∩ J) ⊆ bd R X B := by
      intro v hv
      obtain ⟨hr,miss⟩ := mem_sdiff.mp hv
      obtain ⟨vj,hit⟩ := mem_filter.mp hr
      obtain ⟨b,hb,bv⟩ := hit.resolve_left miss
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ux (ju vj),.inr ⟨b,(mem_inter.mp hb).1,bv⟩⟩,
        fun vb => miss (mem_inter.mpr ⟨vb,vj⟩)⟩
    have iw : Disjoint (bd R J (B ∩ J)) W :=
      Disjoint.mono_left ((sdiff_subset.trans (filter_subset _ _)).trans ju) uw
    have count := card_le_card (union_subset ib wb)
    rw [card_union_of_disjoint iw] at count
    have := gap_card bs cs gap
    omega
  have uc : Disjoint U C := by
    refine disjoint_left.mpr fun c cu cc => ?_
    obtain ⟨J,hj,cj⟩ := mem_biUnion.mp cu
    exact nm J (sp hj) (mem_filter.mp hj).2 ⟨c,mem_inter.mpr ⟨cc,cj⟩⟩
  have wc : Disjoint W C := by
    refine disjoint_left.mpr fun c cw cc => ?_
    obtain ⟨hr,miss⟩ := mem_sdiff.mp (wb cw)
    obtain ⟨b,hb,bc⟩ := (mem_filter.mp hr).2.resolve_left miss
    exact gap.2 b hb c cc bc
  have wx : W ⊆ X := wb.trans (sdiff_subset.trans (filter_subset _ _))
  have count := card_le_card (union_subset (union_subset ux wx) cs)
  have su : U.card = S.card*(3*a+u) := l.union_size sp
  have duw : Disjoint U W := uw
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨uc,wc⟩),card_union_of_disjoint duw,
    su] at count
  have deg := l.degree
  have pos := card_pos.mpr nc
  have limit : S.card*(3*a+u) + C.card ≤ (2*k+1)*(3*a+u) := by
    rw [Nat.add_mul,Nat.mul_assoc,one_mul]
    omega
  refine ⟨nm,S.card,?_,?_,(card_le_card bu).trans_eq su,?_⟩
  · obtain ⟨b,hb⟩ := nb
    obtain ⟨J,hj,bj⟩ := l.cover b (bs hb)
    exact card_pos.mpr ⟨J,mem_filter.mpr ⟨hj,b,mem_inter.mpr ⟨hb,bj⟩⟩⟩
  · have lt : S.card*(3*a+u) < (2*k+1)*(3*a+u) := by omega
    have := Nat.lt_of_mul_lt_mul_right lt
    omega
  rw [Nat.sub_mul]
  omega

end LexPartition

/-- The integer step is the number of quotient vertices meeting the first side. -/
theorem quotient_steps (o : Oriented R X) (f : Free R X) (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2)
    (large : 5*X.card ≤ 16*r ∨ X.card < B.card+C.card+r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : 11*X.card < 16*(B.card+C.card)) :
    ∃ P a k, LexPartition R X P r u a k ∧ 1 ≤ k ∧ k ≤ 4 ∧
      (∀ J ∈ P, (B ∩ J).Nonempty → ¬ (C ∩ J).Nonempty) ∧
      (∃ i, 1 ≤ i ∧ i ≤ 2*k ∧ B.card ≤ i*(3*a+u) ∧ C.card ≤ (2*k+1-i)*(3*a+u)) := by
  obtain ⟨P,a,k,l,kl,ku⟩ := small_quotient o f tx gx size lo hi large bs cs gap nb nc big
  exact ⟨P,a,k,l,kl,ku,l.integral_steps o f size lo hi large bs cs gap nb nc big⟩

/-- The same quotient controls the sizes of the first pair and inherits
a divisibility condition from the second pair. -/
theorem quotient_steps_divisor (o : Oriented R X) (f : Free R X)
    (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2)
    (large : 5*X.card ≤ 16*r ∨ X.card < B.card+C.card+r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : 11*X.card < 16*(B.card+C.card)) (ds : D ⊆ X) (es : E ⊆ X) (de : Gap R D E)
    (hd : r ≤ D.card+1) (he : r+u+2 ≤ E.card) :
    ∃ P a k, LexPartition R X P r u a k ∧ 1 ≤ k ∧ k ≤ 4 ∧
      (3+u)*(3*k+1) ∣ X.card ∧
      (∀ J ∈ P, (B ∩ J).Nonempty → ¬ (C ∩ J).Nonempty) ∧
      (∃ i, 1 ≤ i ∧ i ≤ 2*k ∧ B.card ≤ i*(3*a+u) ∧ C.card ≤ (2*k+1-i)*(3*a+u)) := by
  obtain ⟨P,a,k,l,kl,ku,div⟩ := small_quotient_divisor o f tx gx size lo hi large
    bs cs gap nb nc big ds es de hd he
  exact ⟨P,a,k,l,kl,ku,div,l.integral_steps o f size lo hi large bs cs gap nb nc big⟩

#print axioms LexPartition.integral_steps
#print axioms quotient_steps
#print axioms quotient_steps_divisor
end CH
