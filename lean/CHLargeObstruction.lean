import CHSharp
import CHNonExpanding
import CHPower
import CHArbitraryThird

/-!
# Arbitrarily large nonexpanding interiors

Substitute the old 16-vertex graph for each vertex of a cyclic graph.
The obstruction persists at every scale. The theorem on an arbitrary
third interior nevertheless applies to this family.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH.Example

abbrev Seed := Fin 4 × Fin 4
abbrev Point := (ℕ × ℕ) × Seed

def large (t : ℕ) : Finset Point := block t 0 ×ˢ univ
def largeEdge (t : ℕ) : Point → Point → Prop := lexGraph (edge t) fiberEdge

theorem large_order (t : ℕ) : (large t).card = 48*t+16 := by
  simp only [large, block, card_product, card_range, card_singleton,
    nonexpanding.2.2.2.2.1]
  omega

private theorem large_vt (t : ℕ) : VT (largeEdge t) (large t) := by
  rintro ⟨x,a⟩ h ⟨y,b⟩ h'
  obtain ⟨xx,aa⟩ := mem_product.mp h
  obtain ⟨yy,bb⟩ := mem_product.mp h'
  obtain ⟨p,ep,mp,rp⟩ := block_vt t 0 _ xx _ yy
  obtain ⟨q,eq,mq,rq⟩ := nonexpanding.2.2.1 _ aa _ bb
  refine ⟨p.prodCongr q,Prod.ext ep eq,?_,?_⟩
  · rintro ⟨z,c⟩
    simp only [large, mem_product]
    exact and_congr (mp z) (mq c)
  · rintro ⟨u,c⟩ hu ⟨v,d⟩ hv
    obtain ⟨uu,cc⟩ := mem_product.mp hu
    obtain ⟨vv,dd⟩ := mem_product.mp hv
    exact or_congr (rp u uu v vv) (and_congr p.injective.eq_iff (rq c cc d dd))

private theorem large_reg (t : ℕ) (o : Oriented (largeEdge t) (large t))
    (f : Free (largeEdge t) (large t)) (ob : Oriented (edge t) (block t 0)) :
    Reg (largeEdge t) (large t) (16*t+5) := by
  have v := large_vt t
  obtain ⟨r,gr⟩ := v.reg
  have n := card_pos.mp (show 0 < (large t).card by rw [large_order]; omega)
  obtain ⟨x,hx⟩ := n
  have high := vt_bound ⟨x,hx⟩ o f v gr
  rw [large_order] at high
  have gg := nonexpanding.2.2.2.1
  have lo := lexGraph_degree ob (fun u hu => (block_regular t 0 u hu).1.ge)
    (fun a ha => (gg a ha).1.ge) x hx
  change t * (univ : Finset Seed).card + 5 ≤ (out (largeEdge t) (large t) x).card at lo
  rw [nonexpanding.2.2.2.2.1,(gr x hx).1] at lo
  rwa [show 16*t+5 = r by omega]

/-- The fiber over a single base vertex has at most 16t boundary vertices. -/
theorem large_obstruction (t : ℕ) (pos : 0 < t) :
    Oriented (largeEdge t) (large t) ∧ Free (largeEdge t) (large t) ∧
    VT (largeEdge t) (large t) ∧ Reg (largeEdge t) (large t) (16*t+5) ∧
    ¬ Expands (largeEdge t) (large t) (16*t+5) := by
  have sub : block t 0 ⊆ whole t := subset_union_left.trans subset_union_left
  have ob := (oriented_whole t).sub sub
  have fb := (free_two_blocks t 0 1 (by decide) (by decide)).sub subset_union_left
  have o : Oriented (largeEdge t) (large t) := lexGraph_oriented ob nonexpanding.1
  have f : Free (largeEdge t) (large t) := lexGraph_free ob fb nonexpanding.2.1
  refine ⟨o,f,large_vt t,large_reg t o f ob,?_⟩
  let F : Finset Point := {(0,0)} ×ˢ univ
  have hv : (0,0) ∈ block t 0 := by simp [block]
  have fs : F ⊆ large t := product_subset_product (singleton_subset_iff.mpr hv) (Subset.refl _)
  have sz : F.card = 16 := by
    unfold F
    rw [card_product,card_singleton,nonexpanding.2.2.2.2.1,one_mul]
  have cap : bd (largeEdge t) (large t) F ⊆ out (edge t) (block t 0) (0,0) ×ˢ univ := by
    intro z hz
    obtain ⟨reachZ,miss⟩ := mem_sdiff.mp hz
    obtain ⟨ino,h⟩ := mem_filter.mp reachZ
    obtain ⟨x,hx,e⟩ := h.resolve_left miss
    have zero : x.1 = (0,0) := mem_singleton.mp (mem_product.mp hx).1
    refine mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp ino).1,?_⟩,mem_univ _⟩
    rcases e with ext | ⟨same,_⟩
    · rwa [← zero]
    · exact (miss (mem_product.mpr ⟨mem_singleton.mpr (same.symm.trans zero),mem_univ _⟩)).elim
  have le := card_le_card cap
  rw [card_product,(block_regular t 0 _ hv).1,nonexpanding.2.2.2.2.1] at le
  have size := bd_card (largeEdge t) fs
  rw [sz] at size
  intro e
  have l := e _ fs (card_pos.mp (by omega)) (by rw [large_order]; omega)
  omega

/-- The cross relation can distinguish individual vertices of each fiber.
The second interior needs only an upper bound and the third is unrestricted. -/
theorem triangle_large_extension {t : ℕ} (pos : 0 < t) {Y Z : Finset Point}
    {R : Point → Point → Prop}
    (xy : Disjoint (large t) Y) (rest : Disjoint (large t ∪ Y) Z)
    (ny : Y.card = 42*t+8) (nz : Z.card = t)
    (rx : ∀ x ∈ large t, ∀ y ∈ large t, R x y ↔ largeEdge t x y)
    (gy : ∀ y ∈ Y, (out R Y y).card ≤ 7*t+1)
    (o : Oriented R (large t ∪ Y ∪ Z)) (deg : MinThird R (large t ∪ Y ∪ Z)) :
    ¬ Free R (large t ∪ Y ∪ Z) := by
  obtain ⟨_,_,vt,g,_⟩ := large_obstruction t pos
  have tx : VT R (large t) := by
    intro x hx y hy
    obtain ⟨p,hp,pm,pe⟩ := vt x hx y hy
    refine ⟨p,hp,pm,fun u hu v hv => ?_⟩
    rw [rx _ ((pm _).mpr hu) _ ((pm _).mpr hv),rx u hu v hv,pe u hu v hv]
  have gx : Reg R (large t) (16*t+5) := by
    intro v hv
    have le : out R (large t) v = out (largeEdge t) (large t) v :=
      filter_congr fun x hx => rx v hv x hx
    have rev : out (flip R) (large t) v = out (flip (largeEdge t)) (large t) v :=
      filter_congr fun x hx => rx x hx v hv
    rw [le,rev]
    exact g v hv
  have := large_order t
  exact triangle_arbitrary_third xy rest (card_pos.mp (by omega)) (card_pos.mp (by omega))
    o deg tx gx gy (by omega) (by omega)

/-- Numerical feasibility of the half-and-half orientation described in the paper.
The three counts are the outdegrees in X, Y and a lower bound in Z. -/
theorem large_extension_counts (t : ℕ) (pos : 0 < t) :
    let m := 48*t+16
    let n := 42*t+8
    let N := m+n+t
    N ≤ 3*(16*t+5+n/2) ∧ N ≤ 3*(7*t+1+m/2) ∧ N ≤ 3*(m+n) := by
  dsimp
  omega

end CH.Example
#print axioms CH.Example.large_order
#print axioms CH.Example.large_obstruction
#print axioms CH.Example.triangle_large_extension
#print axioms CH.Example.large_extension_counts
