import CHArithmetic

/-!
# The structure forced by a small boundary at orders 3r+1 through 3r+3

Equality in the degree estimate makes every vertex of an atom send
to its entire external boundary. Its closed second neighborhood outside
the atom has at least twice the size of the boundary. This forces all
vertices of an atom to have the same external predecessors as well.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Blocks

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V J K : Finset α}
    {r u : ℕ} {p : Blocks R V r}

/-- Data of a decomposition at equality in both size estimates. -/
structure Tight (p : Blocks R V r) : Prop where
  o : Oriented R V
  f : Free R V
  g : Reg R V r
  pos : 0 < p.κ
  order : V.card = 3*p.κ + p.h
  degree : r = p.κ + p.a

/-- A deficient boundary leaves exactly the same remainder inside every atom. -/
theorem tight_of_small (p : Blocks R V r) (o : Oriented R V) (f : Free R V)
    (g : Reg R V r) (size : V.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 3)
    (small : p.κ < r) : p.Tight ∧ p.h = 3*p.a+u ∧ 0 < p.a := by
  have ia := p.inner_lt o f
  have d := p.deg
  have b := p.hle
  have eq := Nat.eq_of_dvd_of_lt_two_mul (show V.card - 3*p.κ ≠ 0 by omega)
    (Nat.dvd_sub p.vdiv (dvd_mul_of_dvd_right p.kdiv 3)) (by omega)
  exact ⟨⟨o,f,g,by omega,by omega,by omega⟩,by omega,by omega⟩

namespace Tight
variable (h : p.Tight)
include h

/-- Every vertex of the block has exactly its boundary as external successors. -/
theorem external {x : α} (hj : J ∈ p.parts) (hx : x ∈ J) :
    out R V x \ J = bd R V J := by
  obtain ⟨js,_,_,gj,kj⟩ := p.part J hj
  have eq : out R V x ∩ J = out R J x := by
    ext y
    simp only [out, mem_inter, mem_filter]
    exact ⟨fun t => ⟨t.2,t.1.2⟩, fun t => ⟨⟨js t.1,t.2⟩,t.1⟩⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨e,miss⟩ := mem_sdiff.mp hy
    obtain ⟨yv,xy⟩ := mem_filter.mp e
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨yv, .inr ⟨x,hx,xy⟩⟩,miss⟩
  have count := card_sdiff_add_card_inter (out R V x) J
  rw [eq, (gj x hx).1, (h.g x (js hx)).1] at count
  have deg := h.degree
  omega

theorem sends {x y : α} (hj : J ∈ p.parts) (hx : x ∈ J) (hy : y ∈ bd R V J) :
    R x y := by
  rw [← h.external hj hx] at hy
  exact (mem_filter.mp (mem_sdiff.mp hy).1).2

/-- The remaining vertices outside J and its first two external layers
are exactly the external predecessors of each member of J. -/
theorem predecessors {x : α} (hj : J ∈ p.parts) (hx : x ∈ J) :
    out (flip R) V x \ J = (V \ J) \ reach R V (bd R V J) := by
  obtain ⟨js,jh,_,gj,kj⟩ := p.part J hj
  let S := bd R V J
  have sub : S ⊆ V := sdiff_subset.trans (filter_subset _ _)
  have miss : reach R V S ⊆ V \ J := by
    intro y hy
    obtain ⟨yv,e⟩ := mem_filter.mp hy
    refine mem_sdiff.mpr ⟨yv,fun yj => ?_⟩
    rcases e with ys | ⟨z,zs,zy⟩
    · exact (mem_sdiff.mp ys).2 yj
    exact h.o y yv z (sub zs) (h.sends hj yj zs) zy
  have ext := card_le_card miss
  rw [card_sdiff_of_subset js,jh] at ext
  have hp := p.hp
  have eq := h.order
  have low := p.lower S sub (card_pos.mp (kj.symm ▸ h.pos)) (by omega)
  have ge := bd_card R sub
  change S.card = p.κ at kj
  have inter : out (flip R) V x ∩ J = out (flip R) J x := by
    ext y
    simp only [out, mem_inter, mem_filter]
    exact ⟨fun t => ⟨t.2,t.1.2⟩, fun t => ⟨⟨js t.1,t.2⟩,t.1⟩⟩
  have count := card_sdiff_add_card_inter (out (flip R) V x) J
  rw [inter, (gj x hx).2, (h.g x (js hx)).2] at count
  have deg := h.degree
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨e,yj⟩ := mem_sdiff.mp hy
    obtain ⟨yv,yx⟩ := mem_filter.mp e
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yv,yj⟩, fun ys => ?_⟩
    rcases (mem_filter.mp ys).2 with b | ⟨z,zs,zy⟩
    · exact h.o x (js hx) y yv (h.sends hj hx b) yx
    exact h.f x (js hx) z (sub zs) y yv (h.sends hj hx zs) zy yx
  change ((V \ J) \ reach R V S).card ≤ _
  rw [card_sdiff_of_subset miss, card_sdiff_of_subset js,jh]
  omega

/-- A single arc between distinct blocks forces all arcs in that direction. -/
theorem complete (hj : J ∈ p.parts) (hk : K ∈ p.parts) (ne : J ≠ K)
    {x y : α} (hx : x ∈ J) (hy : y ∈ K) (e : R x y) :
    ∀ a ∈ J, ∀ b ∈ K, R a b := by
  have dis := disjoint_left.mp (p.disj J hj K hk ne)
  have sy := (p.part K hk).1
  have sx := (p.part J hj).1
  have bdY : y ∈ bd R V J := by
    rw [← h.external hj hx]
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨sy hy,e⟩,fun yj => dis yj hy⟩
  intro a ha b hb
  have edge : a ∈ out (flip R) V y \ K :=
    mem_sdiff.mpr ⟨mem_filter.mpr ⟨sx ha,h.sends hj ha bdY⟩, dis ha⟩
  rw [h.predecessors hk hy, ← h.predecessors hk hb] at edge
  exact (mem_filter.mp (mem_sdiff.mp edge).1).2

end Tight
end CH.Blocks

#print axioms CH.Blocks.tight_of_small
#print axioms CH.Blocks.Tight.external
#print axioms CH.Blocks.Tight.predecessors
#print axioms CH.Blocks.Tight.complete
