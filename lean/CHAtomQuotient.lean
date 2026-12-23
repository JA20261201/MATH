import CHAtomOrbit

/-!
# The expanding quotient of a tight atom partition

The quotient is oriented, triangle-free and transitive. Its order is
three times its degree plus one. Any set witnessing failure of expansion
in the quotient would, after replacing every block by its vertices,
contradict the minimum boundary property of the partition.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Blocks

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V J K : Finset α}
    {r : ℕ} {p : Blocks R V r} {S : Finset (Finset α)}

theorem union_card (p : Blocks R V r) (s : S ⊆ p.parts) :
    (S.biUnion id).card = S.card * p.h := by
  have dis : (↑S : Set (Finset α)).PairwiseDisjoint id :=
    fun A ha B hb ne => p.disj A (s ha) B (s hb) ne
  rw [card_biUnion dis]
  exact sum_const_nat fun A ha => (p.part A (s ha)).2.1

theorem partition_card (p : Blocks R V r) : V.card = p.parts.card * p.h := by
  have eq : p.parts.biUnion id = V :=
    Subset.antisymm (biUnion_subset.mpr fun J hj => (p.part J hj).1)
      (fun v hv => mem_biUnion.mpr (p.cover v hv))
  exact (congrArg card eq).symm.trans (p.union_card (Subset.refl _))

private theorem lift_reach (p : Blocks R V r) (s : S ⊆ p.parts) :
    reach R V (S.biUnion id) ⊆ (reach (blockEdge R) p.parts S).biUnion id := by
  intro y hy
  obtain ⟨yv,hit⟩ := mem_filter.mp hy
  rcases hit with ys | ⟨x,hx,e⟩
  · obtain ⟨J,hj,yj⟩ := mem_biUnion.mp ys
    exact mem_biUnion.mpr ⟨J,sub_reach _ s hj,yj⟩
  obtain ⟨J,hj,xj⟩ := mem_biUnion.mp hx
  obtain ⟨K,hk,yk⟩ := p.cover y yv
  refine mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨hk,?_⟩,yk⟩
  by_cases eq : J = K
  · exact .inl (eq ▸ hj)
  exact .inr ⟨J,hj,eq,x,xj,y,yk,e⟩

/-- Every quotient cut lifts to a cut of the union. -/
theorem quotient_expands (p : Blocks R V r) {k : ℕ} (size : p.κ = k*p.h) :
    Expands (blockEdge R) p.parts k := by
  intro T sub ne ext
  have rs : reach (blockEdge R) p.parts T ⊆ p.parts := filter_subset _ _
  have ts : T.biUnion id ⊆ V := biUnion_subset.mpr fun J hj => (p.part J (sub hj)).1
  have tn : (T.biUnion id).Nonempty := by
    rw [← card_pos,p.union_card sub]
    exact Nat.mul_pos (card_pos.mpr ne) p.hp
  have bound := card_le_card (p.lift_reach sub)
  rw [p.union_card rs] at bound
  have miss := bound.trans_lt (Nat.mul_lt_mul_of_pos_right ext p.hp)
  rw [← p.partition_card] at miss
  have lower := p.lower _ ts tn miss
  rw [← bd_card R ts, p.union_card sub, ← bd_card (blockEdge R) sub, Nat.add_mul] at bound
  rw [size] at lower
  exact Nat.le_of_mul_le_mul_right (lower.trans (Nat.le_of_add_le_add_right bound)) p.hp

namespace Tight

variable (h : p.Tight)
include h

theorem edge_iff (hj : J ∈ p.parts) (hk : K ∈ p.parts) (ne : J ≠ K)
    {x y : α} (hx : x ∈ J) (hy : y ∈ K) : R x y ↔ blockEdge R J K := by
  refine ⟨fun e => ⟨ne,x,hx,y,hy,e⟩,?_⟩
  rintro ⟨_,a,ha,b,hb,ab⟩
  exact h.complete hj hk ne ha hb ab x hx y hy

theorem quotient_oriented : Oriented (blockEdge R) p.parts := by
  rintro A ha B hb ⟨ne,x,hx,y,hy,xy⟩ back
  exact h.o x ((p.part A ha).1 hx) y ((p.part B hb).1 hy) xy
    ((h.edge_iff hb ha (Ne.symm ne) hy hx).mpr back)

theorem quotient_free : Free (blockEdge R) p.parts := by
  rintro A ha B hb C hc ⟨_,x,hx,y,hy,xy⟩ bc ca
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by rw [(p.part C hc).2.1]; exact p.hp)
  exact h.f x ((p.part A ha).1 hx) y ((p.part B hb).1 hy) z ((p.part C hc).1 hz) xy
    ((h.edge_iff hb hc bc.1 hy hz).mpr bc) ((h.edge_iff hc ha ca.1 hz hx).mpr ca)

private theorem lift_out (hj : J ∈ p.parts) :
    (out (blockEdge R) p.parts J).biUnion id = bd R V J := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < J.card by rw [(p.part J hj).2.1]; exact p.hp)
  rw [← h.external hj hx]
  ext y
  constructor
  · intro hy
    obtain ⟨K,hk,yk⟩ := mem_biUnion.mp hy
    obtain ⟨kp,e⟩ := mem_filter.mp hk
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(p.part K kp).1 yk,
      (h.edge_iff hj kp e.1 hx yk).mpr e⟩,fun yj => disjoint_left.mp (p.disj J hj K kp e.1) yj yk⟩
  · intro hy
    obtain ⟨e,miss⟩ := mem_sdiff.mp hy
    obtain ⟨yv,xy⟩ := mem_filter.mp e
    obtain ⟨K,hk,yk⟩ := p.cover y yv
    have ne : J ≠ K := fun eq => miss (eq.symm ▸ yk)
    exact mem_biUnion.mpr ⟨K,mem_filter.mpr ⟨hk,ne,x,hx,y,yk,xy⟩,yk⟩

/-- The quotient has a positive degree k, order 3k+1 and expansion by k. -/
theorem quotient (t : VT R V) :
    ∃ k : ℕ, 0 < k ∧ p.κ = k*p.h ∧ p.parts.card = 3*k+1 ∧
      Reg (blockEdge R) p.parts k ∧ Expands (blockEdge R) p.parts k := by
  obtain ⟨k,g⟩ := (h.quotient_vt t).reg
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by have := h.order; have := p.hp; omega)
  obtain ⟨J,hj,_⟩ := p.cover x hx
  have size : p.κ = k*p.h := by
    have s := congrArg card (h.lift_out hj)
    rw [p.union_card (show out (blockEdge R) p.parts J ⊆ p.parts from filter_subset _ _), (p.part J hj).2.2.2.2, (g J hj).1] at s
    exact s.symm
  refine ⟨k,?_,size,?_,g,p.quotient_expands size⟩
  · have pos := h.pos
    rw [size] at pos
    exact Nat.pos_of_mul_pos_right pos
  · apply Nat.eq_of_mul_eq_mul_right p.hp
    rw [← p.partition_card,h.order,size,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]

end Tight
end CH.Blocks

#print axioms CH.Blocks.quotient_expands
#print axioms CH.Blocks.Tight.quotient_oriented
#print axioms CH.Blocks.Tight.quotient_free
#print axioms CH.Blocks.Tight.quotient
