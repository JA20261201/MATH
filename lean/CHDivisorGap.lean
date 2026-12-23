import CHAtomTight
import CHCut

/-!
# A divisibility obstruction from a large separated pair

At order 3r+u, a gap with both sides of size at least r−1 and total
size at least 2r+u+1 forces a factor 3+u. The same inequalities persist
inside a mixed atom until the internal degree is one.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X B C : Finset α} {r u : ℕ}

private theorem divisor_pair (o : Oriented R X) (f : Free R X)
    (tx : VT R X) (gx : Reg R X r) (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 3)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C)
    (b : r ≤ B.card+1) (c : r ≤ C.card+1) (sum : 2*r+u+1 ≤ B.card+C.card) :
    3+u ∣ X.card := by
  induction eqn : X.card using Nat.strong_induction_on generalizing R X B C r with
  | ind n ih =>
    have cap := gap_card bs cs gap
    by_cases one : r = 1
    · rw [show n = 3+u by omega]
    have step : ∀ {Q : α → α → Prop} {L K : Finset α}, Oriented Q X → Free Q X →
        Reg Q X r → L ⊆ X → K ⊆ X → Gap Q L K →
        r ≤ L.card+1 → r ≤ K.card+1 → 2*r+u+1 ≤ L.card+K.card →
        Blocks Q X r → 3+u ∣ X.card := by
      intro Q L K oq fq gq ls ks lk bl ck total p
      have sg := gap_card ls ks lk
      have ext := bd_card Q ls
      have low := p.lower _ ls (card_pos.mp (by omega)) (by omega)
      obtain ⟨tight,ord,pos⟩ := p.tight_of_small oq fq gq size lo hi (by omega)
      have deg := tight.degree
      by_cases final : p.a = 1
      · rw [← show p.h = 3+u by omega]
        exact p.vdiv
      have cov : ∀ J ∈ p.parts, (L ∩ J).Nonempty → bd Q X J ⊆ bd Q X (L ∩ J) := by
        rintro J hj ⟨v,hv⟩ y hy
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hy).1).1,
          .inr ⟨v,hv,tight.sends hj (mem_inter.mp hv).2 hy⟩⟩,
          fun h => (mem_sdiff.mp hy).2 (mem_inter.mp h).2⟩
      obtain ⟨J,hj,jl,jk⟩ := compress oq fq p ls ks lk cov (by omega) (by omega)
        tight.order (Nat.le_of_dvd tight.pos p.kdiv) (by omega) (by omega)
      obtain ⟨jx,jh,jt,jg,_⟩ := p.part J hj
      have gj : Gap Q (L ∩ J) (K ∩ J) :=
        ⟨Disjoint.mono inter_subset_left inter_subset_left lk.1,
          fun v hv w hw => lk.2 v (mem_inter.mp hv).1 w (mem_inter.mp hw).1⟩
      have dh : 3+u ∣ J.card :=
        ih J.card (by have := tight.order; have := tight.pos; omega)
          (oq.sub jx) (fq.sub jx) jt jg (by omega) inter_subset_right inter_subset_right
          gj (by omega) (by omega) (by omega) rfl
      rw [jh] at dh
      exact dvd_trans dh p.vdiv
    rw [← eqn]
    rcases getBlocks (show 2 ≤ X.card by omega) o tx gx with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
    · exact step o f gx bs cs gap b c sum p
    · exact step o.rev f.rev gx.rev cs bs gap.rev c b (by omega) p

/-- In particular, a gap with sizes at least r−1 and r+3 at order 3r+1
forces the order to be divisible by four. -/
theorem divisor_gap (o : Oriented R X) (f : Free R X)
    (tx : VT R X) (gx : Reg R X r) (size : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 3)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C)
    (b : r ≤ B.card+1) (c : r+u+2 ≤ C.card) :
    3+u ∣ X.card :=
  divisor_pair o f tx gx size lo hi bs cs gap b (by omega) (by omega)

end CH

#print axioms CH.divisor_gap
