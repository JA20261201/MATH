import CHQuarter

/-!
# Incompatible violations of the incoming cap

Two violations cannot have the same second part or occur consecutively.
Only the strict inequality 3r < m is used here.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Triple

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {m r : ℕ}

/-- An expanding part is covered by the closed out-neighborhood of
any subset missing at most r vertices. -/
theorem cover_large (e : Expands R X r) (sx : X.card = m) (large : 3*r < m)
    {A : Finset α} (sub : A ⊆ X) (a : m-r ≤ A.card) : reach R X A = X := by
  refine eq_of_subset_of_card_le (filter_subset _ _) ?_
  by_contra! ext
  have b := e A sub (card_pos.mp (by omega)) ext
  have c := bd_card R sub
  omega

variable (h : Triple R X Y Z V m r)
include h

/-- Common predecessors in Y would have too few incoming arcs from both
other parts, contrary to equality in their rows. -/
theorem no_shared (bad : ¬ Safe R X Y (m-r)) : Safe R Z Y (m-r) := by
  by_contra bad'
  have k := h.rot.swap
  obtain ⟨v,hv,_,cv,bv,_⟩ := h.witness bad
  obtain ⟨w,hw,_,cw,bw,_⟩ := k.witness bad'
  have cap : (out (flip R) Y v ∪ out (flip R) Y w).card ≤ Y.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have sum := card_union_add_card_inter (out (flip R) Y v) (out (flip R) Y w)
  have size := h.sy
  have hr := h.large
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (out (flip R) Y v ∩ out (flip R) Y w).card by omega)
  obtain ⟨yv,yw⟩ := mem_inter.mp hy
  obtain ⟨hy,e⟩ := mem_filter.mp yv
  have az := avoid_arc k.sub h.sz h.f (h.rot.sub hy) (h.sub hv) e
  have ax := avoid_arc h.sub h.sx h.f (h.rot.sub hy) (k.sub hw) (mem_filter.mp yw).2
  have cx := h.swap.match_degree (h.reverse_safe bad) hy
  have cz := h.rot.match_degree (k.reverse_safe bad') hy
  have row := h.rot.row hy
  omega

/-- A second violation along Y,Z would give a large subset of X whose
closed out-neighborhood misses the witness of the first violation. -/
theorem no_chain (bad : ¬ Safe R X Y (m-r)) : Safe R Y Z (m-r) := by
  by_contra bad'
  obtain ⟨v,hv,zero,_,bv,_⟩ := h.witness bad
  obtain ⟨w,_,_,_,bw,high⟩ := h.rot.witness bad'
  have safe := h.rot.no_shared bad'
  have hr := h.large
  have eq := cover_large h.ex h.sx hr (filter_subset _ _ : out R X w ⊆ X) bw
  have inside : v ∈ reach R X (out R X w) := eq.symm ▸ hv
  rcases (mem_filter.mp inside).2 with hit | ⟨x,hx,e⟩
  · have := high v hit
    omega
  have hxX := (mem_filter.mp hx).1
  have a := high x hx
  have b := h.rot.rot.swap.match_degree safe hxX
  have c := avoid_arc h.rot.rot.sub h.sz h.f (h.sub hxX) (h.sub hv) e
  omega

end CH.Triple

#print axioms CH.Triple.cover_large
#print axioms CH.Triple.no_shared
#print axioms CH.Triple.no_chain
