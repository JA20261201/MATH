import CHLex

/-!
# Large separated pairs force a four-vertex quotient

A cut leaving fewer than two sevenths of the vertices unused forces
four equal atoms. An atom meeting both sides would have a further
internal boundary, which the remaining slack cannot accommodate.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X B C J : Finset α} {r u : ℕ}

namespace Blocks.Tight

private theorem disjoint_outside {p : Blocks R X r} (t : p.Tight)
    (bs : B ⊆ X) (gap : Gap R B C) (hj : J ∈ p.parts) (c : α) (hc : c ∈ C ∩ J) :
    (B ∪ J).card + p.κ ≤ X.card := by
  obtain ⟨jx,_,_,jg,_⟩ := p.part J hj
  obtain ⟨cc,cj⟩ := mem_inter.mp hc
  let I := out (flip R) X c \ J
  have cnt : I.card = p.κ := by
    have h := card_sdiff_add_card_inter (out (flip R) X c) J
    have eq : out (flip R) X c ∩ J = out (flip R) J c := by
      ext x
      simp only [out,mem_inter,mem_filter]
      exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨jx a.1,a.2⟩,a.1⟩⟩
    rw [eq,(t.g c (jx cj)).2,(jg c cj).2] at h
    unfold I
    have := t.degree
    omega
  have disj : Disjoint (B ∪ J) I := by
    refine disjoint_left.mpr fun x hx hi => ?_
    obtain ⟨h,miss⟩ := mem_sdiff.mp hi
    exact gap.2 x ((mem_union.mp hx).resolve_right miss) c cc (mem_filter.mp h).2
  have h := card_le_card (show (B ∪ J) ∪ I ⊆ X from
    union_subset (union_subset bs jx) (sdiff_subset.trans (filter_subset _ _)))
  rwa [card_union_of_disjoint disj,cnt] at h

private theorem no_mix {p : Blocks R X r} (t : p.Tight)
    (card : X.card = 4*p.h) (atom : p.h = 3*p.a+u) (hi : u ≤ 2) (pos : 0 < p.a)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C)
    (big : 5*X.card < 7*(B.card+C.card))
    (hj : J ∈ p.parts) (bj : (B ∩ J).Nonempty) (cj : (C ∩ J).Nonempty) : False := by
  obtain ⟨jx,jh,jt,jg,jk⟩ := p.part J hj
  obtain ⟨b,hb⟩ := bj
  obtain ⟨c,hc⟩ := cj
  have inner : (reach R J (B ∩ J)).card < J.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _,fun full => ?_⟩
    rcases (mem_filter.mp (full (mem_inter.mp hc).2)).2 with h|⟨x,hx,xc⟩
    · exact disjoint_left.mp gap.1 (mem_inter.mp h).1 (mem_inter.mp hc).1
    exact gap.2 x (mem_inter.mp hx).1 c (mem_inter.mp hc).1 xc
  have inside := inner_expand_sharp (t.o.sub jx) (t.f.sub jx) jt jg
    (by have := t.order; have := p.hp; have := t.degree; omega)
    (by have := p.hp; omega) inter_subset_right ⟨b,hb⟩ inner
  have sub : bd R X J ∪ bd R J (B ∩ J) ⊆ bd R X (B ∩ J) := by
    apply union_subset
    · intro x hx
      have edge := t.sends hj (mem_inter.mp hb).2 hx
      obtain ⟨hr,miss⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hr).1,.inr ⟨b,hb,edge⟩⟩,
        fun xj => miss (mem_inter.mp xj).2⟩
    intro x hx
    obtain ⟨hr,miss⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨jx (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩,miss⟩
  have sep : Disjoint (bd R X J) (bd R J (B ∩ J)) :=
    disjoint_left.mpr fun x h k => (mem_sdiff.mp h).2 (mem_filter.mp (mem_sdiff.mp k).1).1
  have sum := card_le_card sub
  rw [card_union_of_disjoint sep,jk] at sum
  have lower : p.κ ≤ (bd R X (B ∪ J)).card := by
    by_cases h : (reach R X (B ∪ J)).card < X.card
    · exact p.lower _ (union_subset bs jx) ⟨b,mem_union_left _ (mem_inter.mp hb).1⟩ h
    have := t.disjoint_outside bs gap hj c hc
    have := bd_card R (union_subset bs jx)
    omega
  have := submod R bs jx
  have := gap_card bs cs gap
  have := t.order
  omega

private theorem one_side {p : Blocks R X r} (t : p.Tight)
    (card : X.card = 4*p.h) (atom : p.h = 3*p.a+u) (hi : u ≤ 2) (pos : 0 < p.a)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C)
    (nb : B.Nonempty) (nc : C.Nonempty) (big : 5*X.card < 7*(B.card+C.card)) :
    (4*B.card ≤ X.card ∧ 2*C.card ≤ X.card) ∨
    (4*C.card ≤ X.card ∧ 2*B.card ≤ X.card) := by
  have eq := t.order
  have miss (J : Finset α) (hj : J ∈ p.parts) (hit : (B ∩ J).Nonempty) :
      Gap R J C := by
    refine ⟨disjoint_left.mpr fun v vj vc => t.no_mix card atom hi pos bs cs gap big hj hit
      ⟨v,mem_inter.mpr ⟨vc,vj⟩⟩,?_⟩
    intro v vj w wc vw
    obtain ⟨b,hb⟩ := hit
    have wj : w ∉ J := fun h => t.no_mix card atom hi pos bs cs gap big hj
      ⟨b,hb⟩ ⟨w,mem_inter.mpr ⟨wc,h⟩⟩
    have edge := t.sends hj (mem_inter.mp hb).2 (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨cs wc,.inr ⟨v,vj,vw⟩⟩,wj⟩)
    exact gap.2 b (mem_inter.mp hb).1 w wc edge
  obtain ⟨b,hb⟩ := nb
  obtain ⟨J,hj,bj⟩ := p.cover b (bs hb)
  obtain ⟨jx,jh,_,_,jk⟩ := p.part J hj
  have gj := miss J hj ⟨b,mem_inter.mpr ⟨hb,bj⟩⟩
  have upC := gap_card jx cs gj
  by_cases h : B ⊆ J
  · have := card_le_card h
    omega
  obtain ⟨w,wb,wj⟩ := not_subset.mp h
  obtain ⟨K,hk,wk⟩ := p.cover w (bs wb)
  obtain ⟨kx,kh,_,_,_⟩ := p.part K hk
  have gk := miss K hk ⟨w,mem_inter.mpr ⟨wb,wk⟩⟩
  have g : Gap R (J ∪ K) C := by
    refine ⟨disjoint_union_left.mpr ⟨gj.1,gk.1⟩,?_⟩
    intro v hv u hu e
    rcases mem_union.mp hv with hj|hk
    · exact gj.2 v hj u hu e
    exact gk.2 v hk u hu e
  have jkdis := p.disj J hj K hk (fun e => wj (e.symm ▸ wk))
  have cnt := gap_card (union_subset jx kx) cs g
  have low := p.lower _ (union_subset jx kx) ⟨b,mem_union_left _ bj⟩
    (by have := bd_card R (union_subset jx kx); have := card_pos.mpr nc; omega)
  rw [card_union_of_disjoint jkdis] at cnt
  obtain ⟨c,hc⟩ := nc
  obtain ⟨L,hl,cl⟩ := p.cover c (cs hc)
  have hd : Disjoint B L := disjoint_left.mpr fun v vb vl =>
    t.no_mix card atom hi pos bs cs gap big hl ⟨v,mem_inter.mpr ⟨vb,vl⟩⟩
      ⟨c,mem_inter.mpr ⟨hc,cl⟩⟩
  have upB := t.disjoint_outside bs gap hl c (mem_inter.mpr ⟨hc,cl⟩)
  rw [card_union_of_disjoint hd,(p.part L hl).2.1] at upB
  omega

end Blocks.Tight

private theorem four_step (o : Oriented R X) (f : Free R X) (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2) (large : 2*X.card ≤ 7*r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : 5*X.card < 7*(B.card+C.card)) (p : Blocks R X r) :
    (∃ P a, LexPartition R X P r u a 1) ∧
    ((4*B.card ≤ X.card ∧ 2*C.card ≤ X.card) ∨ (4*C.card ≤ X.card ∧ 2*B.card ≤ X.card)) := by
  have cap := gap_card bs cs gap
  have bdB := bd_card R bs
  have h := p.lower _ bs nb (by have := card_pos.mpr nc; omega)
  have small : p.κ < r := by omega
  obtain ⟨t,atom,pos⟩ := p.tight_of_small o f gx size lo (by omega) small
  have order := t.order
  have eq := Nat.eq_of_dvd_of_lt_two_mul t.pos.ne' p.kdiv (by omega)
  have card : X.card = 4*p.h := by omega
  obtain ⟨k,l⟩ := p.lex o f tx gx size lo (by omega) small
  have k1 : k = 1 := by
    have deg := l.degree
    have := t.degree
    rw [← atom] at deg
    have mult : k*p.h = 1*p.h := by omega
    exact Nat.eq_of_mul_eq_mul_right p.hp mult
  subst k
  exact ⟨⟨p.parts,p.a,l⟩,t.one_side card atom hi pos bs cs gap nb nc big⟩

private theorem four_quotient (o : Oriented R X) (f : Free R X) (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2) (large : 2*X.card ≤ 7*r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : 5*X.card < 7*(B.card+C.card)) :
    (∃ P a, LexPartition R X P r u a 1) ∧
    ((4*B.card ≤ X.card ∧ 2*C.card ≤ X.card) ∨ (4*C.card ≤ X.card ∧ 2*B.card ≤ X.card)) := by
  rcases getBlocks (show 2 ≤ X.card by omega) o tx gx with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · exact four_step o f tx gx size lo hi large bs cs gap nb nc big p
  obtain ⟨⟨P,a,l⟩,choice⟩ := four_step o.rev f.rev tx.rev gx.rev size lo hi large
    cs bs gap.rev nc nb (by omega) p
  exact ⟨⟨P,a,l.rev⟩,or_comm.mp choice⟩

/-- A separated pair covering more than five sevenths forces a lexicographic
partition over a four-vertex oriented regular graph of degree one. -/
theorem five_sevenths_lex (o : Oriented R X) (f : Free R X) (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2) (large : 2*X.card ≤ 7*r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : 5*X.card < 7*(B.card+C.card)) : ∃ P a, LexPartition R X P r u a 1 :=
  (four_quotient o f tx gx size lo hi large bs cs gap nb nc big).1

/-- Each side occupies at most half the vertices and one at most a quarter. -/
theorem five_sevenths (o : Oriented R X) (f : Free R X) (tx : VT R X) (gx : Reg R X r)
    (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2) (large : 2*X.card ≤ 7*r)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty)
    (big : 5*X.card < 7*(B.card+C.card)) :
    (4*B.card ≤ X.card ∧ 2*C.card ≤ X.card) ∨ (4*C.card ≤ X.card ∧ 2*B.card ≤ X.card) :=
  (four_quotient o f tx gx size lo hi large bs cs gap nb nc big).2

#print axioms five_sevenths_lex
#print axioms five_sevenths
end CH
