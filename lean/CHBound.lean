import CHAtom

/-! A separation inequality for triangle-free vertex-transitive oriented graphs. -/
open Finset
open scoped Classical
noncomputable section
namespace CH
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V S T B C J : Finset α} {r : ℕ}

private theorem bound_step (o : Oriented R V) (f : Free R V) (g : Reg R V r)
    (ne : V.Nonempty) (p : Blocks R V r) (ar : 3*p.a < p.h) : 3*r < V.card := by
  by_contra! bad
  obtain ⟨v,hv⟩ := ne
  obtain ⟨ho,hi⟩ := g v hv
  have vv : ¬R v v := fun h => o v hv v hv h h
  have ip : v ∉ out (flip R) V v := fun hv' => vv (mem_filter.mp hv').2
  have sub : out R V v ⊆ V := filter_subset _ _
  have si : insert v (out (flip R) V v) ⊆ V := insert_subset hv (filter_subset _ _)
  have gap : Gap R (out R V v) (insert v (out (flip R) V v)) := by
    constructor
    · apply disjoint_left.mpr
      intro w hw he
      obtain ⟨hwv,hw'⟩ := mem_filter.mp hw
      rcases mem_insert.mp he with rfl | he
      · exact vv hw'
      · exact o v hv w hwv hw' (mem_filter.mp he).2
    · intro b hb c hc e
      obtain ⟨hbv,hb'⟩ := mem_filter.mp hb
      rcases mem_insert.mp hc with rfl | hc'
      · exact o _ hv b hbv hb' e
      · exact f v hv b hbv c (si hc) hb' e (mem_filter.mp hc').2
  have sg := gap_card sub si gap
  rw [card_insert_of_notMem ip] at sg
  have pe := p.lower _ sub (card_pos.mp (by omega)) (by have := bd_card R sub; omega)
  have hd := Nat.le_of_dvd (show 0 < V.card - 3*p.κ by omega)
    (Nat.dvd_sub p.vdiv (dvd_mul_of_dvd_right p.kdiv 3))
  have := p.deg
  omega

/-- The vertex-transitive case, via the divisibility of the smallest boundary. -/
theorem vt_bound (ne : V.Nonempty) (o : Oriented R V) (f : Free R V) (t : VT R V)
    (g : Reg R V r) : 3*r < V.card := by
  induction eqn : V.card using Nat.strong_induction_on generalizing V r R with
  | ind n ih =>
    by_cases size : 2 ≤ V.card
    · have small (P : α → α → Prop) (op : Oriented P V) (fp : Free P V)
          (p : Blocks P V r) : 3*p.a < p.h := by
        obtain ⟨v,hv⟩ := ne
        obtain ⟨J,hJ,hvJ⟩ := p.cover v hv
        obtain ⟨s,c,tJ,gJ,_⟩ := p.part J hJ
        have lt : p.h < n := by have := p.hp; have := p.hle; omega
        exact ih p.h lt ⟨v,hvJ⟩ (op.sub s) (fp.sub s) tJ gJ c
      rw [← eqn]
      rcases getBlocks size o t g with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
      · exact bound_step o f g ne p (small R o f p)
      · exact bound_step o.rev f.rev g.rev ne p (small (flip R) o.rev f.rev p)
    · obtain ⟨v,hv⟩ := ne
      have vv : v ∉ out R V v := fun h =>
        o v hv v hv (mem_filter.mp h).2 (mem_filter.mp h).2
      have sub : insert v (out R V v) ⊆ V := insert_subset hv (filter_subset _ _)
      have le := card_le_card sub
      rw [card_insert_of_notMem vv, (g _ hv).1] at le
      omega

private theorem inner_step (o : Oriented R J) (f : Free R J)
    {a : ℕ} (p : Blocks R J a) (large : J.card ≤ 6*a+1) (pos : 0 < J.card) :
    a < 2*p.κ := by
  obtain ⟨v,hv⟩ := card_pos.mp pos
  obtain ⟨L,hL,hvL⟩ := p.cover v hv
  obtain ⟨s,c,tL,gL,_⟩ := p.part L hL
  have ar := vt_bound ⟨v,hvL⟩ (o.sub s) (f.sub s) tL gL
  have hl := p.hle
  have de := p.deg
  have kp : 0 < p.κ := by omega
  have := Nat.le_of_dvd kp p.kdiv
  omega

/-- The endpoint 6a+1 is allowed because two disjoint blocks of order
at least 3a+1 would already require 6a+2 vertices. -/
theorem inner_expand_sharp (o : Oriented R J) (f : Free R J) (t : VT R J) {a : ℕ}
    (g : Reg R J a) (large : J.card ≤ 6*a+1) (pos : 0 < J.card) (s : T ⊆ J)
    (nt : T.Nonempty) (ext : (reach R J T).card < J.card) :
    a < 2*(bd R J T).card := by
  have size : 2 ≤ J.card := by
    have := bd_card R s
    have := card_pos.mpr nt
    omega
  rcases getBlocks size o t g with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · have := inner_step o f p large pos
    have := p.lower T s nt ext
    omega
  · have := inner_step o.rev f.rev p large pos
    have lb : p.κ ≤ (bd R J T).card := p.lower_rev T s nt ext
    omega

/-- An internal cut with nonempty exterior in a sufficiently dense block. -/
theorem inner_expand (o : Oriented R J) (f : Free R J) (t : VT R J) {a : ℕ}
    (g : Reg R J a) (large : J.card ≤ 6*a) (pos : 0 < J.card) (s : T ⊆ J)
    (nt : T.Nonempty) (ext : (reach R J T).card < J.card) :
    a < 2*(bd R J T).card :=
  inner_expand_sharp o f t g (by omega) pos s nt ext

#print axioms CH.vt_bound
#print axioms CH.inner_expand_sharp
#print axioms CH.inner_expand
end CH
