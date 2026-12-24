import CHDivisorGap
import CHLex

/-!
# Large separated pairs and small lexicographic quotients

If a separated pair leaves less than five sixteenths of the vertices
unused, its block admits a lexicographic quotient of degree at most four.
A second, extremal pair forces an extra divisor inside an atom of the
same quotient. The two separated pairs need not be related.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X B C D E : Finset α} {r u : ℕ}

/-- An extremal pair descends to an atom, in either orientation. -/
private theorem atom_divisor {p : Blocks R X r} (t : p.Tight)
    (atom : p.h = 3*p.a+u) (pos : 0 < p.a) (lo : 1 ≤ u) (hi : u ≤ 2)
    (ds : D ⊆ X) (es : E ⊆ X) (de : Gap R D E)
    (hd : r ≤ D.card+1) (he : r ≤ E.card+1)
    (large : r+u+2 ≤ D.card ∨ r+u+2 ≤ E.card) : 3+u ∣ p.h := by
  by_cases one : p.a = 1
  · rw [show p.h = 3+u by omega]
  have deg := t.degree
  have cap := gap_card ds es de
  have order := t.order
  have cov : ∀ J ∈ p.parts, (D ∩ J).Nonempty → bd R X J ⊆ bd R X (D ∩ J) := by
    rintro J hj ⟨v,hv⟩ y hy
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1,
      .inr ⟨v,hv,t.sends hj (mem_inter.mp hv).2 hy⟩⟩,
      fun h => (mem_sdiff.mp hy).2 (mem_inter.mp h).2⟩
  obtain ⟨J,hj,jd,je⟩ := compress t.o t.f p ds es de cov (by omega) (by omega)
    t.order (Nat.le_of_dvd t.pos p.kdiv) (by omega) (by omega)
  obtain ⟨jx,jh,jt,jg,_⟩ := p.part J hj
  have gj : Gap R (D ∩ J) (E ∩ J) :=
    ⟨Disjoint.mono inter_subset_left inter_subset_left de.1,
      fun v hv w hw => de.2 v (mem_inter.mp hv).1 w (mem_inter.mp hw).1⟩
  rw [← jh]
  rcases large with dl|el
  · exact divisor_gap (t.o.sub jx).rev (t.f.sub jx).rev jt.rev jg.rev
      (u := u) (by omega) lo (by omega) inter_subset_right inter_subset_right gj.rev
      (by omega) (by omega)
  exact divisor_gap (t.o.sub jx) (t.f.sub jx) jt jg (u := u) (by omega) lo
    (by omega) inter_subset_right inter_subset_right gj (by omega) (by omega)

private theorem small_step {j : ℕ} (o : Oriented R X) (f : Free R X) (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2) (large : X.card < B.card+C.card+r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : (2*j+1)*X.card < (3*j+1)*(B.card+C.card)) (p : Blocks R X r) :
    ∃ k, LexPartition R X p.parts r u p.a k ∧ 1 ≤ k ∧ k < j ∧
      (∀ {D E : Finset α}, D ⊆ X → E ⊆ X → Gap R D E →
        r ≤ D.card+1 → r ≤ E.card+1 → (r+u+2 ≤ D.card ∨ r+u+2 ≤ E.card) →
        (3+u)*(3*k+1) ∣ X.card) := by
  have cap := gap_card bs cs gap
  have bdB := bd_card R bs
  have h := p.lower _ bs nb (by have := card_pos.mpr nc; omega)
  have small : p.κ < r := by omega
  obtain ⟨t,atom,pos⟩ := p.tight_of_small o f gx size lo (by omega) small
  obtain ⟨k,l⟩ := p.lex o f tx gx size lo (by omega) small
  have order := t.order
  have km : p.κ = k*p.h := by
    have deg := l.degree
    rw [← atom] at deg
    have := t.degree
    omega
  have smallK : k < j := by
    by_contra! gt
    have room : B.card+C.card+p.κ ≤ X.card := by omega
    have compare : j*p.h ≤ p.κ := (Nat.mul_le_mul_right p.h gt).trans_eq km.symm
    linarith only [big, Nat.mul_le_mul_left (3*j+1) room,compare,congrArg (j * ·) order]
  refine ⟨k,l,l.outer_pos,smallK,?_⟩
  intro D E ds es de hd he more
  have dh := atom_divisor t atom pos lo hi ds es de hd he more
  rw [order,km,show 3*(k*p.h)+p.h = p.h*(3*k+1) by ring]
  exact mul_dvd_mul dh (dvd_refl _)

/-- Above the threshold (2j+1)/(3j+1), the quotient degree is less than j. -/
theorem quotient_with_test {j : ℕ} (o : Oriented R X) (f : Free R X)
    (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2) (large : X.card < B.card+C.card+r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : (2*j+1)*X.card < (3*j+1)*(B.card+C.card)) :
    ∃ P a k, LexPartition R X P r u a k ∧ 1 ≤ k ∧ k < j ∧
      (∀ {D E : Finset α}, D ⊆ X → E ⊆ X → Gap R D E →
        r ≤ D.card+1 → r+u+2 ≤ E.card → (3+u)*(3*k+1) ∣ X.card) := by
  have cap := gap_card bs cs gap
  rcases getBlocks (show 2 ≤ X.card by omega) o tx gx with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · obtain ⟨k,l,kl,ku,test⟩ := small_step o f tx gx size lo hi large bs cs gap nb nc big p
    refine ⟨p.parts,p.a,k,l,kl,ku,?_⟩
    intro D E ds es de hd he
    exact test ds es de hd (by omega) (.inr he)
  obtain ⟨k,l,kl,ku,test⟩ := small_step (j := j) o.rev f.rev tx.rev gx.rev size lo hi (by omega)
    cs bs gap.rev nc nb (by rw [Nat.add_comm C.card B.card]; exact big) p
  refine ⟨p.parts,p.a,k,l.rev,kl,ku,?_⟩
  intro D E ds es de hd he
  exact test es ds de.rev (by omega) hd (.inl he)

/-- The quotient has order four, seven, ten or thirteen. -/
theorem small_quotient (o : Oriented R X) (f : Free R X) (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2) (large : 5*X.card ≤ 16*r ∨ X.card < B.card+C.card+r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : 11*X.card < 16*(B.card+C.card)) :
    ∃ P a k, LexPartition R X P r u a k ∧ 1 ≤ k ∧ k ≤ 4 := by
  obtain ⟨P,a,k,l,kl,ku,_⟩ := quotient_with_test (j := 5) o f tx gx size lo hi (by omega) bs cs gap nb nc big
  exact ⟨P,a,k,l,kl,by omega⟩

/-- The extra factor comes from the atom of the same partition. -/
theorem small_quotient_divisor (o : Oriented R X) (f : Free R X)
    (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2) (large : 5*X.card ≤ 16*r ∨ X.card < B.card+C.card+r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : 11*X.card < 16*(B.card+C.card)) (ds : D ⊆ X) (es : E ⊆ X) (de : Gap R D E)
    (hd : r ≤ D.card+1) (he : r+u+2 ≤ E.card) :
    ∃ P a k, LexPartition R X P r u a k ∧ 1 ≤ k ∧ k ≤ 4 ∧ (3+u)*(3*k+1) ∣ X.card := by
  obtain ⟨P,a,k,l,kl,ku,test⟩ :=
    quotient_with_test (j := 5) o f tx gx size lo hi (by omega) bs cs gap nb nc big
  exact ⟨P,a,k,l,kl,by omega,test ds es de hd he⟩

#print axioms quotient_with_test
#print axioms small_quotient
#print axioms small_quotient_divisor
end CH
