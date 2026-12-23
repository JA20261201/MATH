import CHBound

/-! A separation inequality for triangle-free vertex-transitive oriented graphs. -/
open Finset
open scoped Classical
noncomputable section
namespace CH
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V S T B C J : Finset α} {r : ℕ}

set_option maxHeartbeats 800000

private theorem sep_ext (s : B ⊆ V) (u : C ⊆ V) (gap : Gap R B C)
    (g : Reg R V r) (p : Blocks R V r) (hj : J ∈ p.parts)
    (nt : (B ∩ J).Nonempty) (large : p.h ≤ r) (cm : p.κ < C.card) :
    (reach R V (B ∪ J)).card < V.card := by
  obtain ⟨js,jh,_,_,jk⟩ := p.part J hj
  obtain ⟨b,hb⟩ := nt
  obtain ⟨bb,bj⟩ := mem_inter.mp hb
  by_contra! bad
  have full := eq_of_subset_of_card_le (show reach R V (B ∪ J) ⊆ V from filter_subset _ _) bad
  have sub : C ∪ out R V b ⊆ reach R V J := by
    apply union_subset
    · intro c hc
      have mc : c ∈ reach R V (B ∪ J) := full.symm ▸ u hc
      refine mem_filter.mpr ⟨u hc, ?_⟩
      rcases (mem_filter.mp mc).2 with h|⟨v,hv,e⟩
      · exact .inl ((mem_union.mp h).resolve_left (fun h' => disjoint_left.mp gap.1 h' hc))
      · exact .inr ⟨v,(mem_union.mp hv).resolve_left (fun h' => gap.2 v h' c hc e),e⟩
    · intro c hc
      exact mem_filter.mpr ⟨(mem_filter.mp hc).1,.inr ⟨b,bj,(mem_filter.mp hc).2⟩⟩
  have dis : Disjoint C (out R V b) :=
    disjoint_left.mpr fun c hc h => gap.2 b bb c hc (mem_filter.mp h).2
  have h := card_le_card sub
  rw [card_union_of_disjoint dis, (g b (s bb)).1, ← bd_card R js] at h
  omega

private theorem sep_cover (o : Oriented R V) (s : B ⊆ V) (u : C ⊆ V) (gap : Gap R B C)
    (g : Reg R V r) (p : Blocks R V r) (hj : J ∈ p.parts)
    (nt : (B ∩ J).Nonempty) (large : p.h ≤ r) (cm : p.κ < C.card)
    (tight : (bd R V B).card + p.κ + p.a ≤ 2*r) :
    bd R V J ⊆ bd R V (B ∩ J) := by
  obtain ⟨js,_,_,_,jk⟩ := p.part J hj
  have bu := union_subset s js
  have lo := p.lower _ bu (nt.mono (inter_subset_left.trans subset_union_left))
    (sep_ext s u gap g p hj nt large cm)
  have sm := submod R s js
  obtain ⟨b,hb⟩ := nt
  have bv := s (mem_inter.mp hb).1
  have bb : b ∉ out R V b := fun h =>
    o b bv b bv (mem_filter.mp h).2 (mem_filter.mp h).2
  have reachB : insert b (out R V b) ⊆ reach R V (B ∩ J) := by
    refine insert_subset (mem_filter.mpr ⟨bv,.inl hb⟩) ?_
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,.inr ⟨b,hb,(mem_filter.mp hv).2⟩⟩
  have lb := card_le_card reachB
  rw [card_insert_of_notMem bb, (g b bv).1, ← bd_card R (inter_subset_left.trans s)] at lb
  have big : p.κ + p.a < (B ∩ J).card + r := by omega
  intro v hv
  obtain ⟨vr,vj⟩ := mem_sdiff.mp hv
  have vv := (mem_filter.mp vr).1
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨vv, .inr ?_⟩, fun h => vj (mem_inter.mp h).2⟩
  by_contra hn
  obtain ⟨K,hk,vk⟩ := p.cover v vv
  obtain ⟨ks,_,_,kg,_⟩ := p.part K hk
  let I := (p.parts.filter (fun L => v ∈ bd R V L)).biUnion id
  have sub : (B ∩ J) ∪ (out (flip R) V v \ out (flip R) K v) ⊆ I := by
    apply union_subset
    · intro z hz
      exact mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,hv⟩,(mem_inter.mp hz).2⟩
    · intro z hz
      obtain ⟨zv,ze⟩ := mem_sdiff.mp hz
      obtain ⟨zw,edge⟩ := mem_filter.mp zv
      obtain ⟨L,hL,zL⟩ := p.cover z zw
      have vl : v ∉ L := by
        intro hvL
        have eq : L = K := by
          by_contra neq
          exact disjoint_left.mp (p.disj L hL K hk neq) hvL vk
        exact ze (mem_filter.mpr ⟨eq ▸ zL,edge⟩)
      exact mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨hL,mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨vv,.inr ⟨z,zL,edge⟩⟩,vl⟩⟩,zL⟩
  have dis : Disjoint (B ∩ J) (out (flip R) V v \ out (flip R) K v) :=
    disjoint_left.mpr fun z hz h => hn ⟨z,hz,(mem_filter.mp (mem_sdiff.mp h).1).2⟩
  have ok : out (flip R) K v ⊆ out (flip R) V v := filter_subset_filter _ ks
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis,card_sdiff_of_subset ok,(g v vv).2,(kg v vk).2] at hc
  have hi : I.card = p.κ := p.incoming v vv
  omega

private theorem mixed_bd (o : Oriented R V) (f : Free R V) (p : Blocks R V r)
    (hj : J ∈ p.parts) (mix : (C ∩ J).Nonempty) (nt : (B ∩ J).Nonempty)
    (gap : Gap R B C) (cov : bd R V J ⊆ bd R V (B ∩ J))
    (large : p.h ≤ 6*p.a+1) : 2*p.κ + p.a < 2*(bd R V (B ∩ J)).card := by
  obtain ⟨js,jh,jt,jg,jk⟩ := p.part J hj
  have ext : (reach R J (B ∩ J)).card < J.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _, ?_⟩
    intro sub
    obtain ⟨c,hc⟩ := mix
    obtain ⟨cc,cj⟩ := mem_inter.mp hc
    rcases (mem_filter.mp (sub cj)).2 with h|⟨v,hv,e⟩
    · exact disjoint_left.mp gap.1 (mem_inter.mp h).1 cc
    · exact gap.2 v (mem_inter.mp hv).1 c cc e
  have ib := inner_expand_sharp (o.sub js) (f.sub js) jt jg (by omega)
    (by have := p.hp; omega) inter_subset_right nt ext
  have sub : bd R V J ∪ bd R J (B ∩ J) ⊆ bd R V (B ∩ J) := by
    refine union_subset cov ?_
    intro v hv
    obtain ⟨h,a⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨js (mem_filter.mp h).1,(mem_filter.mp h).2⟩,a⟩
  have dis : Disjoint (bd R V J) (bd R J (B ∩ J)) :=
    disjoint_left.mpr fun _ h t => (mem_sdiff.mp h).2 (mem_filter.mp (mem_sdiff.mp t).1).1
  have h := card_le_card sub
  rw [card_union_of_disjoint dis,jk] at h
  omega

private theorem unique_mix (o : Oriented R V) (f : Free R V) (p : Blocks R V r)
    (s : B ⊆ V) (gap : Gap R B C) (large : p.h ≤ 6*p.a+1)
    (low : (bd R V B).card < p.κ + p.a)
    (cov : ∀ J ∈ p.parts, (B ∩ J).Nonempty → bd R V J ⊆ bd R V (B ∩ J))
    (Q : Finset α) (qv : Q ⊆ V) (bq : B ⊆ Q) (small : Q.card + p.κ ≤ V.card)
    (incl : ∀ J ∈ p.parts, (B ∩ J).Nonempty → J ⊆ Q)
    {K : Finset α} (hj : J ∈ p.parts) (hk : K ∈ p.parts)
    (bj : (B ∩ J).Nonempty) (bk : (B ∩ K).Nonempty)
    (cj : (C ∩ J).Nonempty) (ck : (C ∩ K).Nonempty) : J = K := by
  by_contra neq
  have jv := (p.part J hj).1
  have kv := (p.part K hk).1
  have eq : (B ∪ J) ∩ K = B ∩ K := by
    ext v
    simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨h,hk'⟩
      exact ⟨h.resolve_right (fun hj' => disjoint_left.mp (p.disj J hj K hk neq) hj' hk'),hk'⟩
    · exact fun h => ⟨.inl h.1,h.2⟩
  have sj := submod R s jv
  have sk := submod R (union_subset s jv) kv
  rw [eq] at sk
  have ij := mixed_bd o f p hj cj bj gap (cov J hj bj) large
  have ik := mixed_bd o f p hk ck bk gap (cov K hk bk) large
  have sub := union_subset (union_subset bq (incl J hj bj)) (incl K hk bk)
  have lower : p.κ ≤ (bd R V (B ∪ J ∪ K)).card := by
    by_cases h : (reach R V (B ∪ J ∪ K)).card < V.card
    · exact p.lower _ (sub.trans qv) (bj.mono
        (inter_subset_left.trans (subset_union_left.trans subset_union_left))) h
    · have := bd_card R (sub.trans qv)
      have := card_le_card sub
      omega
  have := (p.part J hj).2.2.2.2
  have := (p.part K hk).2.2.2.2
  omega

/-- Compress the occupied blocks to a single mixed block. -/
theorem compress (o : Oriented R V) (f : Free R V) (p : Blocks R V r)
    (s : B ⊆ V) (u : C ⊆ V) (gap : Gap R B C)
    (cov : ∀ J ∈ p.parts, (B ∩ J).Nonempty → bd R V J ⊆ bd R V (B ∩ J))
    (large : p.h ≤ 6*p.a+1) (low : (bd R V B).card < p.κ + p.a)
    (eq : V.card = 3*p.κ + p.h) (kh : p.h ≤ p.κ)
    (bm : p.κ < B.card) (cm : p.κ < C.card) :
    ∃ J ∈ p.parts, B.card ≤ (B ∩ J).card + p.κ ∧ C.card ≤ (C ∩ J).card + p.κ := by
  let F := p.parts.filter (fun L => (B ∩ L).Nonempty)
  let Q := F.biUnion id
  have qv : Q ⊆ V := biUnion_subset.mpr fun L h => (p.part L (mem_filter.mp h).1).1
  have incl : ∀ L ∈ p.parts, (B ∩ L).Nonempty → L ⊆ Q :=
    fun L hL hn _ h => mem_biUnion.mpr ⟨L,mem_filter.mpr ⟨hL,hn⟩,h⟩
  have bq : B ⊆ Q := by
    intro v hv
    obtain ⟨L,hL,vl⟩ := p.cover v (s hv)
    exact incl L hL ⟨v,mem_inter.mpr ⟨hv,vl⟩⟩ vl
  have miss (L : Finset α) (hL : L ∈ F) {v : α} (vc : v ∈ C) : v ∉ bd R V L := by
    intro hl
    obtain ⟨h,n⟩ := mem_filter.mp hL
    obtain ⟨vr,vs⟩ := mem_sdiff.mp (cov L h n hl)
    obtain ⟨b,hb,edge⟩ := (mem_filter.mp vr).2.resolve_left vs
    exact gap.2 b (mem_inter.mp hb).1 v vc edge
  have small : Q.card + p.κ ≤ V.card := by
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < C.card by omega)
    let I := (p.parts.filter (fun L => c ∈ bd R V L)).biUnion id
    have iv : I ⊆ V := biUnion_subset.mpr fun L h => (p.part L (mem_filter.mp h).1).1
    have dis : Disjoint Q I := by
      apply disjoint_left.mpr
      intro v hq hi
      obtain ⟨L,hl,vl⟩ := mem_biUnion.mp hq
      obtain ⟨K,hk,vk⟩ := mem_biUnion.mp hi
      obtain ⟨k₁,k₂⟩ := mem_filter.mp hk
      exact disjoint_left.mp (p.disj L (mem_filter.mp hl).1 K k₁
        (fun e => miss L hl hc (e.symm ▸ k₂))) vl vk
    have h := card_le_card (union_subset qv iv)
    have hi : I.card = p.κ := p.incoming c (u hc)
    rwa [card_union_of_disjoint dis,hi] at h
  have div : p.h ∣ Q.card := by
    have pair : (F : Set (Finset α)).PairwiseDisjoint id :=
      fun L hl K hk e => p.disj L (mem_filter.mp hl).1 K (mem_filter.mp hk).1 e
    have e : Q.card = F.card * p.h := (card_biUnion pair).trans
      (sum_const_nat fun L hl => (p.part L (mem_filter.mp hl).1).2.1)
    rw [e]
    exact dvd_mul_left _ _
  have qb := card_le_card bq
  have ql := Nat.le_of_dvd (show 0 < Q.card - p.κ by omega) (Nat.dvd_sub div p.kdiv)
  have gapQ : Gap R Q (C \ Q) := by
    refine ⟨disjoint_left.mpr (fun _ h he => (mem_sdiff.mp he).2 h), ?_⟩
    intro v hv c hc edge
    obtain ⟨L,hl,vl⟩ := mem_biUnion.mp hv
    obtain ⟨cc,cq⟩ := mem_sdiff.mp hc
    exact miss L hl cc (mem_sdiff.mpr ⟨mem_filter.mpr ⟨u cc,.inr ⟨v,vl,edge⟩⟩,
      fun cl => cq (mem_biUnion.mpr ⟨L,hl,cl⟩)⟩)
  have hgap := gap_card qv (sdiff_subset.trans u) gapQ
  have hlow : p.κ ≤ (bd R V Q).card := by
    by_cases e : (reach R V Q).card < V.card
    · exact p.lower _ qv (card_pos.mp (by omega)) e
    · have := bd_card R qv
      omega
  have cs := card_sdiff_add_card_inter C Q
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (C ∩ Q).card by omega)
  obtain ⟨cv,q⟩ := mem_inter.mp hv
  obtain ⟨L,hl,vl⟩ := mem_biUnion.mp q
  obtain ⟨lj,lb⟩ := mem_filter.mp hl
  have sub : C ∩ Q ⊆ C ∩ L := by
    intro z hz
    obtain ⟨zc,zq⟩ := mem_inter.mp hz
    obtain ⟨K,hk,zk⟩ := mem_biUnion.mp zq
    obtain ⟨kj,kb⟩ := mem_filter.mp hk
    have e := unique_mix o f p s gap large low cov Q qv bq small incl lj kj lb kb
      ⟨v,mem_inter.mpr ⟨cv,vl⟩⟩ ⟨z,mem_inter.mpr ⟨zc,zk⟩⟩
    exact mem_inter.mpr ⟨zc,(show z ∈ L from e.symm ▸ (show z ∈ K from zk))⟩
  have ic := card_le_card sub
  have jh := (p.part L lj).2.1
  have ce := card_le_card (show C ∩ L ⊆ L from inter_subset_right)
  have qm : Q.card ≤ p.κ + p.h := by
    by_contra! gt
    have := Nat.le_of_dvd (show 0 < Q.card - (p.κ+p.h) by omega)
      (Nat.dvd_sub div (Nat.dvd_add p.kdiv (dvd_refl _)))
    omega
  have ub := card_le_card (show B ∪ L ⊆ Q from union_subset bq (incl L lj lb))
  have := card_union_add_card_inter B L
  exact ⟨L,lj,by omega,by omega⟩

private theorem descend (o : Oriented R V) (f : Free R V) (g : Reg R V r)
    (s : B ⊆ V) (u : C ⊆ V) (gap : Gap R B C)
    (b : V.card < 2*B.card + C.card) (c : V.card < B.card + 2*C.card)
    (bad : 4*V.card ≤ 3*(B.card+C.card)+6*r+1) (vr : 3*r < V.card)
    (p : Blocks R V r) :
    ∃ (J : Finset α) (a : ℕ), J ⊆ V ∧ J.card < V.card ∧ VT R J ∧ Reg R J a ∧
      J.card < 2*(B ∩ J).card + (C ∩ J).card ∧ J.card < (B ∩ J).card + 2*(C ∩ J).card ∧
      4*J.card ≤ 3*((B ∩ J).card+(C ∩ J).card)+6*a+1 := by
  have sg := gap_card s u gap
  have bn : B.Nonempty := card_pos.mp (by omega)
  have low := p.lower _ s bn (by have := bd_card R s; omega)
  have hp := p.hp
  have dg := p.deg
  have hl := p.hle
  have ar : 3*p.a < p.h := by
    obtain ⟨v,hv⟩ := bn
    obtain ⟨K,hK,_⟩ := p.cover v (s hv)
    obtain ⟨ks,kc,kt,kg,_⟩ := p.part K hK
    rw [← kc]
    exact vt_bound (card_pos.mp (by omega)) (o.sub ks) (f.sub ks) kt kg
  have eq : V.card = 3*p.κ + p.h := by
    have := Nat.eq_of_dvd_of_lt_two_mul (show V.card - 3*p.κ ≠ 0 by omega)
      (Nat.dvd_sub p.vdiv (dvd_mul_of_dvd_right p.kdiv 3)) (by omega)
    omega
  have kh := Nat.le_of_dvd (show 0 < p.κ by omega) p.kdiv
  have cov : ∀ K ∈ p.parts, (B ∩ K).Nonempty → bd R V K ⊆ bd R V (B ∩ K) := by
    intro K hK nt
    exact sep_cover o s u gap g p hK nt (by omega) (by omega) (by omega)
  obtain ⟨K,hK,bc,cc⟩ := compress o f p s u gap cov (by omega) (by omega)
    eq kh (by omega) (by omega)
  obtain ⟨ks,kc,kt,kg,_⟩ := p.part K hK
  exact ⟨K,p.a,ks,by omega,kt,kg,by omega,by omega,by omega⟩

/-- When both sides exceed the unused remainder the separation bound
has at least two units of slack. The extra unit matters for orders
congruent to one modulo three. -/
theorem cut_sharp (o : Oriented R V) (f : Free R V) (t : VT R V) (g : Reg R V r)
    (s : B ⊆ V) (u : C ⊆ V) (gap : Gap R B C)
    (b : V.card < 2*B.card + C.card) (c : V.card < B.card + 2*C.card) :
    3*(B.card+C.card)+6*r+1 < 4*V.card := by
  induction n : V.card using Nat.strong_induction_on generalizing R V B C r with
  | ind n ih =>
    by_contra! bad
    have sg := gap_card s u gap
    have size : 2 ≤ V.card := by omega
    have vr := vt_bound (card_pos.mp (by omega)) o f t g
    have step : ∀ {Q : α → α → Prop} {L K : Finset α}, Oriented Q V → Free Q V →
        Reg Q V r → L ⊆ V → K ⊆ V → Gap Q L K →
        V.card < 2*L.card + K.card → V.card < L.card + 2*K.card →
        4*V.card ≤ 3*(L.card+K.card)+6*r+1 → Blocks Q V r → False := by
      intro Q L K oq fq gq ls ks lk bl ck bad' p
      obtain ⟨J,a,js,jl,jt,jg,bj,cj,opp⟩ := descend oq fq gq ls ks lk bl ck bad' vr p
      have gj : Gap Q (L ∩ J) (K ∩ J) :=
        ⟨Disjoint.mono inter_subset_left inter_subset_left lk.1,
          fun v hv w hw => lk.2 v (mem_inter.mp hv).1 w (mem_inter.mp hw).1⟩
      exact (not_lt_of_ge opp) (ih J.card (by omega) (oq.sub js) (fq.sub js)
        jt jg inter_subset_right inter_subset_right gj bj cj rfl)
    rcases getBlocks size o t g with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
    · exact step o f g s u gap b c (by omega) p
    · exact step o.rev f.rev g.rev u s gap.rev (by omega) (by omega) (by omega) p

/-- If no arc goes from B to C and each side is larger than the
unused remainder, their combined size obeys a strict separation bound. -/
theorem cut (o : Oriented R V) (f : Free R V) (t : VT R V) (g : Reg R V r)
    (s : B ⊆ V) (u : C ⊆ V) (gap : Gap R B C)
    (b : V.card < 2*B.card + C.card) (c : V.card < B.card + 2*C.card) :
    3*(B.card+C.card)+6*r < 4*V.card := by
  have := cut_sharp o f t g s u gap b c
  omega

end CH

#print axioms CH.cut_sharp
#print axioms CH.cut
