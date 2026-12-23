import CHAtomQuotient

/-!
# Lexicographic decomposition at orders 3r+1 through 3r+3

A nonexpanding triangle-free transitive graph in this range has an
expanding transitive quotient of order 3k+1 and isomorphic transitive
fibers of order 3a+u. Both degrees k and a are positive. Between distinct
fibers the quotient determines every arc.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {V : Finset α} {P : Finset (Finset α)} {r u a k : ℕ}

/-- Expansion by the same amount holds for the reversed relation. -/
theorem Expands.rev (e : Expands R V r) : Expands (flip R) V r := by
  intro T ts tn te
  let U := V \ reach (flip R) V T
  have us : U ⊆ V := sdiff_subset
  have cardU : U.card = V.card - (reach (flip R) V T).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have gap : Gap R U T := by
    constructor
    · exact disjoint_left.mpr fun x xu xt => (mem_sdiff.mp xu).2 (sub_reach _ ts xt)
    · exact fun x xu y yt xy => (mem_sdiff.mp xu).2
        (mem_filter.mpr ⟨us xu,.inr ⟨y,yt,xy⟩⟩)
  have := gap_card us ts gap
  have := bd_card R us
  have := bd_card (flip R) ts
  have := card_pos.mpr tn
  have := e U us (card_pos.mp (by omega)) (by omega)
  omega

omit [DecidableEq α] in
theorem blockEdge_rev (R : α → α → Prop) : blockEdge (flip R) = flip (blockEdge R) := by
  funext A B
  apply propext
  constructor
  · rintro ⟨ne,x,hx,y,hy,e⟩
    exact ⟨Ne.symm ne,y,hy,x,hx,e⟩
  · rintro ⟨ne,x,hx,y,hy,e⟩
    exact ⟨Ne.symm ne,y,hy,x,hx,e⟩

/-- An explicit partition exhibiting a lexicographic product. -/
structure LexPartition (R : α → α → Prop) (V : Finset α) (P : Finset (Finset α))
    (r u a k : ℕ) : Prop where
  inner_pos : 0 < a
  outer_pos : 0 < k
  degree : r = k * (3*a+u) + a
  order : P.card = 3*k+1
  cover : ∀ v ∈ V, ∃ J ∈ P, v ∈ J
  disj : ∀ J ∈ P, ∀ K ∈ P, J ≠ K → Disjoint J K
  part : ∀ J ∈ P, J ⊆ V ∧ J.card = 3*a+u ∧ VT R J ∧ Reg R J a
  iso : ∀ J ∈ P, ∀ K ∈ P, ∃ e : Equiv.Perm α, J.image e = K ∧
    ∀ x ∈ J, ∀ y ∈ J, R (e x) (e y) ↔ R x y
  cross : ∀ J ∈ P, ∀ K ∈ P, J ≠ K → ∀ x ∈ J, ∀ y ∈ K, R x y ↔ blockEdge R J K
  transitive : VT (blockEdge R) P
  oriented : Oriented (blockEdge R) P
  free : Free (blockEdge R) P
  regular : Reg (blockEdge R) P k
  expands : Expands (blockEdge R) P k

theorem LexPartition.rev (l : LexPartition R V P r u a k) :
    LexPartition (flip R) V P r u a k := by
  refine ⟨l.inner_pos,l.outer_pos,l.degree,l.order,l.cover,l.disj,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro J hj
    obtain ⟨sub,size,t,g⟩ := l.part J hj
    exact ⟨sub,size,t.rev,g.rev⟩
  · intro J hj K hk
    obtain ⟨e,w,rel⟩ := l.iso J hj K hk
    exact ⟨e,w,fun x hx y hy => rel y hy x hx⟩
  · rw [blockEdge_rev]
    exact fun J hj K hk ne x hx y hy => l.cross K hk J hj (Ne.symm ne) y hy x hx
  · rw [blockEdge_rev]; exact l.transitive.rev
  · rw [blockEdge_rev]; exact l.oriented.rev
  · rw [blockEdge_rev]; exact l.free.rev
  · rw [blockEdge_rev]; exact l.regular.rev
  · rw [blockEdge_rev]; exact l.expands.rev

theorem Blocks.lex (p : Blocks R V r) (o : Oriented R V) (f : Free R V)
    (t : VT R V) (g : Reg R V r) (size : V.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 3)
    (small : p.κ < r) : ∃ k, LexPartition R V p.parts r u p.a k := by
  obtain ⟨h,inner,pa⟩ := p.tight_of_small o f g size lo hi small
  obtain ⟨k,pk,sk,order,reg,exp⟩ := h.quotient t
  refine ⟨k,pa,pk,?_,order,p.cover,p.disj,?_,?_,?_,h.quotient_vt t,h.quotient_oriented,
    h.quotient_free,reg,exp⟩
  · exact h.degree.trans (by rw [sk,inner])
  · intro J hj
    obtain ⟨s,c,v,d,_⟩ := p.part J hj
    exact ⟨s,c.trans inner,v,d⟩
  · intro J hj K hk
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < J.card by rw [(p.part J hj).2.1]; exact p.hp)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < K.card by rw [(p.part K hk).2.1]; exact p.hp)
    have js := (p.part J hj).1
    obtain ⟨e,rfl,ev,er⟩ := t x (js hx) y ((p.part K hk).1 hy)
    exact ⟨e,h.preserve e ev er hj hk hx hy,fun a ha b hb => er a (js ha) b (js hb)⟩
  · exact fun _ hj _ hk ne _ hx _ hy => h.edge_iff hj hk ne hx hy

/-- A failure of expansion in the tight range forces a genuine product.
The statement holds in the original orientation even if the minimum atom
was obtained by reversing all the edges. -/
theorem nonexpanding_lex (o : Oriented R V) (f : Free R V) (t : VT R V) (g : Reg R V r)
    (size : V.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 3) (bad : ¬ Expands R V r) :
    ∃ P a k, LexPartition R V P r u a k := by
  unfold Expands at bad
  push Not at bad
  obtain ⟨T,ts,tn,te,small⟩ := bad
  have two : 2 ≤ V.card := by
    have := card_pos.mpr tn
    have := card_le_card (sub_reach R ts)
    omega
  rcases getBlocks two o t g with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · obtain ⟨k,l⟩ := p.lex o f t g size lo hi ((p.lower T ts tn te).trans_lt small)
    exact ⟨p.parts,p.a,k,l⟩
  · obtain ⟨k,l⟩ := p.lex o.rev f.rev t.rev g.rev size lo hi
      ((p.lower_rev T ts tn te).trans_lt small)
    exact ⟨p.parts,p.a,k,l.rev⟩

/-- Conversely a whole fiber witnesses the failure of expansion. -/
theorem LexPartition.nonexpanding (l : LexPartition R V P r u a k) : ¬ Expands R V r := by
  intro exp
  have hp := l.outer_pos
  have hi := l.inner_pos
  have pc := l.order
  obtain ⟨J,hj⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨js,jh,_,_⟩ := l.part J hj
  have jn := card_pos.mp (show 0 < J.card by omega)
  let Q := out (blockEdge R) P J
  have qs : Q ⊆ P := filter_subset _ _
  have dis : (↑Q : Set (Finset α)).PairwiseDisjoint id :=
    fun A ha B hb ne => l.disj A (qs ha) B (qs hb) ne
  have cap : bd R V J ⊆ Q.biUnion id := by
    intro y hy
    obtain ⟨yr,yj⟩ := mem_sdiff.mp hy
    obtain ⟨yv,e⟩ := mem_filter.mp yr
    obtain ⟨x,hx,xy⟩ := e.resolve_left yj
    obtain ⟨K,hk,yk⟩ := l.cover y yv
    exact mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨hk,fun eq => yj (eq.symm ▸ yk),x,hx,y,yk,xy⟩,yk⟩
  have count : (Q.biUnion id).card = k * (3*a+u) := by
    rw [card_biUnion dis]
    change (∑ L ∈ Q, L.card) = _
    rw [sum_const_nat (fun L hl => (l.part L (qs hl)).2.1)]
    exact congrArg (fun n => n*(3*a+u)) (l.regular J hj).1
  have bound := (card_le_card cap).trans_eq count
  have size : (insert J Q).card < P.card := by
    have jnq : J ∉ Q := fun miss => (mem_filter.mp miss).2.1 rfl
    have qc : Q.card = k := (l.regular J hj).1
    rw [card_insert_of_notMem jnq,qc]
    omega
  obtain ⟨K,hk,miss⟩ := exists_mem_notMem_of_card_lt_card size
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < K.card by rw [(l.part K hk).2.1]; omega)
  have ext : (reach R V J).card < V.card := by
    apply card_lt_card
    refine ⟨filter_subset _ _,fun all => ?_⟩
    have ne : J ≠ K := fun eq => miss (mem_insert.mpr (.inl eq.symm))
    rcases (mem_filter.mp (all ((l.part K hk).1 hy))).2 with yj | ⟨x,hx,xy⟩
    · exact disjoint_left.mp (l.disj J hj K hk ne) yj hy
    exact miss (mem_insert.mpr (.inr (mem_filter.mpr ⟨hk,ne,x,hx,y,hy,xy⟩)))
  have := exp J js jn ext
  have := l.degree
  omega

theorem nonexpanding_iff_lex (o : Oriented R V) (f : Free R V) (t : VT R V)
    (g : Reg R V r) (size : V.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 3) :
    ¬ Expands R V r ↔ ∃ P a k, LexPartition R V P r u a k :=
  ⟨nonexpanding_lex o f t g size lo hi,fun ⟨_,_,_,l⟩ => l.nonexpanding⟩

end CH

#print axioms CH.Expands.rev
#print axioms CH.Blocks.lex
#print axioms CH.nonexpanding_lex
#print axioms CH.nonexpanding_iff_lex
