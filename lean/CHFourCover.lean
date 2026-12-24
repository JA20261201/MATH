import CHQuotientSteps
import CHCycle

/-!
# Locating a large separated pair in a four-cycle

An occupied side above one quarter must fit in two consecutive blocks
when the pair covers more than five sevenths. The other side lies in
the block just before them.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X B C : Finset α} {P : Finset (Finset α)} {r a : ℕ}

private theorem four_blocks (l : LexPartition R X P r 1 a 1)
    {J₁ : Finset α} (h1 : J₁ ∈ P) :
    ∃ J₀ ∈ P, ∃ J₂ ∈ P, ∃ J₃ ∈ P,
      blockEdge R J₀ J₁ ∧ blockEdge R J₁ J₂ ∧ blockEdge R J₂ J₃ ∧
      blockEdge R J₃ J₀ ∧ J₀ ≠ J₂ ∧ J₁ ≠ J₃ := by
  have nextBlock (J : Finset α) (hj : J ∈ P) : ∃ K ∈ P, blockEdge R J K := by
    obtain ⟨K,hk⟩ := card_pos.mp (show 0 < (out (blockEdge R) P J).card by
      rw [(l.regular J hj).1]; decide)
    exact ⟨K,mem_filter.mp hk⟩
  obtain ⟨J₀,h0⟩ := card_pos.mp (show 0 < (out (flip (blockEdge R)) P J₁).card by
    rw [(l.regular J₁ h1).2]; decide)
  obtain ⟨h0,e01⟩ := mem_filter.mp h0
  change blockEdge R J₀ J₁ at e01
  obtain ⟨J₂,h2,e12⟩ := nextBlock J₁ h1
  obtain ⟨J₃,h3,e23⟩ := nextBlock J₂ h2
  obtain ⟨K,hk,e3k⟩ := nextBlock J₃ h3
  have n02 : J₀ ≠ J₂ := fun e => l.oriented J₀ h0 J₁ h1 e01 (e.symm ▸ e12)
  have n13 : J₁ ≠ J₃ := fun e => l.oriented J₁ h1 J₂ h2 e12 (e.symm ▸ e23)
  have n03 : J₀ ≠ J₃ := fun e => l.free J₀ h0 J₁ h1 J₂ h2 e01 e12 (e.symm ▸ e23)
  have eq : {J₀,J₁,J₂,J₃} = P := by
    apply eq_of_subset_of_card_le
    · exact insert_subset h0 (insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3)))
    rw [l.order]
    simp [e01.1,e12.1,e23.1,n02,n13,n03]
  refine ⟨J₀,h0,J₂,h2,J₃,h3,e01,e12,e23,?_,n02,n13⟩
  rw [← eq] at hk
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with e|e|e|e
  · exact e ▸ e3k
  · exact (l.free J₁ h1 J₂ h2 J₃ h3 e12 e23 (e ▸ e3k)).elim
  · exact (l.oriented J₂ h2 J₃ h3 e23 (e ▸ e3k)).elim
  exact (e3k.1 e.symm).elim

/-- A large first side nearly covers two successive blocks. The second
side is contained in their predecessor. -/
theorem four_cover (o : Oriented R X) (f : Free R X) (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+1) (large : 16 ≤ X.card)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nc : C.Nonempty)
    (big : 5*X.card < 7*(B.card+C.card)) (wide : X.card < 4*B.card) :
    ∃ J₀ J₁ J₂ J₃ a h, Remainder.Cycle R X J₀ J₁ J₂ J₃ a h ∧
      X.card = 4*h ∧ r = h+a ∧ B ⊆ J₂ ∪ J₃ ∧ C ⊆ J₁ ∧
      7*((J₂ ∪ J₃) \ B).card < h := by
  obtain ⟨P,a,k,l,kl,_,nm,i,_,iu,ib,ic⟩ := quotient_steps o f tx gx size (by decide)
    (by decide) (.inl (by omega)) bs cs gap (card_pos.mp (by omega)) nc (by omega)
  have one : k = 1 := by
    have sum : B.card + C.card ≤ (2*k+1)*(3*a+1) := by
      have := Nat.mul_le_mul_right (3*a+1) (show i ≤ 2*k+1 by omega)
      rw [Nat.sub_mul] at ic
      omega
    rw [Nat.add_mul,Nat.mul_assoc,one_mul] at sum
    have := l.degree
    by_contra! bad
    have := Nat.mul_le_mul_right (3*a+1) (show 2 ≤ k by omega)
    omega
  subst k
  have deg : r = (3*a+1)+a := by simpa only [one_mul] using l.degree
  have total : X.card = 4*(3*a+1) := by omega
  obtain ⟨c,hc⟩ := nc
  obtain ⟨J₁,h1,c1⟩ := l.cover c (cs hc)
  obtain ⟨J₀,h0,J₂,h2,J₃,h3,e01,e12,e23,e30,n02,n13⟩ := four_blocks l h1
  obtain ⟨s0,z0,_,_⟩ := l.part J₀ h0
  obtain ⟨s1,z1,t1,g1⟩ := l.part J₁ h1
  obtain ⟨s2,z2,_,_⟩ := l.part J₂ h2
  obtain ⟨s3,z3,_,_⟩ := l.part J₃ h3
  have d01 := l.disj J₀ h0 J₁ h1 e01.1
  have d23 := l.disj J₂ h2 J₃ h3 e23.1
  have ds : Disjoint (J₀ ∪ J₁) (J₂ ∪ J₃) :=
    disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨l.disj J₀ h0 J₂ h2 n02,l.disj J₀ h0 J₃ h3 e30.1.symm⟩,
       disjoint_union_right.mpr ⟨l.disj J₁ h1 J₂ h2 e12.1,l.disj J₁ h1 J₃ h3 n13⟩⟩
  have cover : J₀ ∪ J₁ ∪ (J₂ ∪ J₃) = X := by
    apply eq_of_subset_of_card_le (union_subset (union_subset s0 s1) (union_subset s2 s3))
    rw [card_union_of_disjoint ds,card_union_of_disjoint d01,card_union_of_disjoint d23]
    omega
  have cyc : Remainder.Cycle R X J₀ J₁ J₂ J₃ a (3*a+1) :=
    ⟨cover,d01,d23,ds,z0,z1,z2,z3,rfl,t1,g1,
      fun x hx y hy => (l.cross J₀ h0 J₁ h1 e01.1 x hx y hy).mpr e01,
      fun x hx y hy => (l.cross J₁ h1 J₂ h2 e12.1 x hx y hy).mpr e12,
      fun x hx y hy => (l.cross J₂ h2 J₃ h3 e23.1 x hx y hy).mpr e23,
      fun x hx y hy => (l.cross J₃ h3 J₀ h0 e30.1 x hx y hy).mpr e30⟩
  have b23 : B ⊆ J₂ ∪ J₃ := by
    intro b hb
    have hx := bs hb
    rw [← cover] at hx
    refine (mem_union.mp hx).resolve_left fun bad => ?_
    rcases mem_union.mp bad with b0|b1
    · exact gap.2 b hb c hc (cyc.e01 b b0 c c1)
    exact nm J₁ h1 ⟨b,mem_inter.mpr ⟨hb,b1⟩⟩ ⟨c,mem_inter.mpr ⟨hc,c1⟩⟩
  obtain ⟨p,bp,p3⟩ := not_subset.mp (show ¬ B ⊆ J₃ from fun e => by
    have := card_le_card e; omega)
  obtain ⟨q,bq,q2⟩ := not_subset.mp (show ¬ B ⊆ J₂ from fun e => by
    have := card_le_card e; omega)
  have p2 := (mem_union.mp (b23 bp)).resolve_right p3
  have q3 := (mem_union.mp (b23 bq)).resolve_left q2
  have sub : C ⊆ J₁ := by
    intro x hx
    have all := cs hx
    rw [← cover] at all
    rcases mem_union.mp all with x01|x23
    · exact (mem_union.mp x01).resolve_left fun x0 => gap.2 q bq x hx (cyc.e30 q q3 x x0)
    rcases mem_union.mp x23 with x2|x3
    · exact (nm J₂ h2 ⟨p,mem_inter.mpr ⟨bp,p2⟩⟩ ⟨x,mem_inter.mpr ⟨hx,x2⟩⟩).elim
    exact (nm J₃ h3 ⟨q,mem_inter.mpr ⟨bq,q3⟩⟩ ⟨x,mem_inter.mpr ⟨hx,x3⟩⟩).elim
  refine ⟨J₀,J₁,J₂,J₃,a,3*a+1,cyc,total,deg,b23,sub,?_⟩
  have := card_le_card sub
  rw [card_sdiff_of_subset b23,card_union_of_disjoint d23]
  omega

#print axioms four_cover
end CH
