import CHQuotientSteps

/-!
# A predecessor fiber in a four-vertex quotient

The first side of a large separated pair meets a block that is disjoint
from the second side. Its successor is also disjoint from the second
side. A subset of the second side larger than a fiber must therefore
meet the next block.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.LexPartition

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {Y B C W : Finset α} {P : Finset (Finset α)} {s a : ℕ}

/-- Some point of `W` receives every edge from a fiber disjoint from `C`. -/
theorem predecessor_fiber (l : LexPartition R Y P s 2 a 1)
    (o : Oriented R Y) (f : Free R Y) (sy : Y.card = 3*s+2) (ha : 2 ≤ a)
    (bs : B ⊆ Y) (cs : C ⊆ Y) (gap : Gap R B C) (nb : B.Nonempty)
    (big : 11*Y.card < 16*(B.card+C.card)) (ws : W ⊆ C) (large : 3*a+2 < W.card) :
    ∃ w ∈ W, ∃ J ∈ P, Disjoint J C ∧ ∀ t ∈ J, R t w := by
  have deg := l.degree
  have nc : C.Nonempty := by
    have := card_le_card ws
    exact card_pos.mp (by omega)
  have nm := (l.integral_steps o f sy (by decide) (by decide) (.inr (by omega))
    bs cs gap nb nc big).1
  obtain ⟨b,hb⟩ := nb
  obtain ⟨A,ap,ba⟩ := l.cover b (bs hb)
  have ac : Disjoint A C := disjoint_left.mpr fun c ca cc =>
    nm A ap ⟨b,mem_inter.mpr ⟨hb,ba⟩⟩ ⟨c,mem_inter.mpr ⟨cc,ca⟩⟩
  have successor (J : Finset α) (jp : J ∈ P) : ∃ K ∈ P, blockEdge R J K := by
    obtain ⟨K,hk⟩ := card_pos.mp (show 0 < (out (blockEdge R) P J).card by
      rw [(l.regular J jp).1]; decide)
    exact ⟨K,mem_filter.mp hk⟩
  obtain ⟨D,dp,ad⟩ := successor A ap
  obtain ⟨F,fp,df⟩ := successor D dp
  have af : A ≠ F := fun e => l.oriented A ap D dp ad (e.symm ▸ df)
  have dc : Disjoint D C := disjoint_left.mpr fun c cd cc =>
    gap.2 b hb c cc ((l.cross A ap D dp ad.1 b ba c cd).mpr ad)
  have meet : (W ∩ F).Nonempty := by
    by_contra no
    let S := P \ {A,D,F}
    have sp : S ⊆ P := sdiff_subset
    have triple : ({A,D,F} : Finset (Finset α)) ⊆ P :=
      insert_subset ap (insert_subset dp (singleton_subset_iff.mpr fp))
    have one : S.card = 1 := by
      unfold S
      rw [card_sdiff_of_subset triple,l.order]
      simp [ad.1,df.1,af]
    have sub : W ⊆ S.biUnion id := by
      intro w hw
      obtain ⟨K,kp,wk⟩ := l.cover w (cs (ws hw))
      refine mem_biUnion.mpr ⟨K,mem_sdiff.mpr ⟨kp,?_⟩,wk⟩
      simp only [mem_insert,mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact disjoint_left.mp ac wk (ws hw)
      · exact disjoint_left.mp dc wk (ws hw)
      exact no ⟨w,mem_inter.mpr ⟨hw,wk⟩⟩
    have bound := (card_le_card sub).trans_eq (l.union_size sp)
    rw [one,one_mul] at bound
    exact (not_lt_of_ge bound) large
  obtain ⟨w,hw⟩ := meet
  exact ⟨w,(mem_inter.mp hw).1,D,dp,dc,fun t ht =>
    (l.cross D dp F fp df.1 t ht w (mem_inter.mp hw).2).mpr df⟩

end CH.LexPartition

#print axioms CH.LexPartition.predecessor_fiber
