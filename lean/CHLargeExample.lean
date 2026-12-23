import CHLargeObstruction

/-!
# A concrete parity orientation with an arbitrarily large nonexpanding part

Keep the first part and the ambient type of CHLargeObstruction. The two
copies of the second cycle are indexed by two seed values. In the first
part, exactly half of each 16-point fiber has each parity. Cross arcs
therefore distinguish vertices even within a single fiber.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Example

/-- The two values of the copy index of the second cycle. -/
def copies : Finset Seed := {(0,0),(1,0)}

/-- Each copy is a cycle with forward offsets from one to 7t+1. -/
def parityY (t : ℕ) : Finset Point := block (7*t+1) 1 ×ˢ copies

def parityZ (t : ℕ) : Finset Point := (range t ×ˢ {2}) ×ˢ {(0,0)}

def parityV (t : ℕ) : Finset Point := large t ∪ parityY t ∪ parityZ t

/-- Use the first coordinate of the seed for the parity bit. -/
def bit (a : Seed) : ℕ := a.1.val % 2

/-- Equal parity sends X to Y, unequal parity sends Y to X.
Every vertex of Z sends to all of X and Y, and Z has no internal arcs. -/
def parityEdge (t : ℕ) (x y : Point) : Prop :=
  match x.1.2, y.1.2 with
  | 0, 0 => largeEdge t x y
  | 1, 1 => x.2 = y.2 ∧ edge (7*t+1) x.1 y.1
  | 0, 1 => bit x.2 = bit y.2
  | 1, 0 => bit y.2 ≠ bit x.2
  | 2, 0 => True
  | 2, 1 => True
  | _, _ => False

variable {t : ℕ} {x y z : Point}

private theorem tagX (hx : x ∈ large t) : x.1.2 = 0 :=
  mem_singleton.mp (mem_product.mp (mem_product.mp hx).1).2

private theorem tagY (hy : y ∈ parityY t) : y.1.2 = 1 :=
  mem_singleton.mp (mem_product.mp (mem_product.mp hy).1).2

private theorem tagZ (hz : z ∈ parityZ t) : z.1.2 = 2 :=
  mem_singleton.mp (mem_product.mp (mem_product.mp hz).1).2

private theorem disXY (t : ℕ) : Disjoint (large t) (parityY t) := by
  refine disjoint_left.mpr fun v hx hy => ?_
  have := tagX hx
  have := tagY hy
  omega

private theorem disZ (t : ℕ) : Disjoint (large t ∪ parityY t) (parityZ t) := by
  refine disjoint_left.mpr fun v hv hz => ?_
  have := tagZ hz
  rcases mem_union.mp hv with hx|hy
  · have := tagX hx
    omega
  have := tagY hy
  omega

private theorem ycard (t : ℕ) : (parityY t).card = 42*t+8 := by
  have nc : copies.card = 2 := by decide
  rw [parityY,card_product,nc,block,card_product,card_range,card_singleton]
  omega

private theorem zcard (t : ℕ) : (parityZ t).card = t := by
  simp [parityZ]

theorem parity_order (t : ℕ) : (parityV t).card = 91*t+24 := by
  rw [parityV,card_union_of_disjoint (disZ t),card_union_of_disjoint (disXY t),
    large_order,ycard,zcard]
  omega

theorem parity_on_large (hx : x ∈ large t) (hy : y ∈ large t) :
    parityEdge t x y ↔ largeEdge t x y := by
  simp [parityEdge,tagX hx,tagX hy]

private theorem parity_oriented (pos : 0 < t) : Oriented (parityEdge t) (parityV t) := by
  intro u hu v hv
  simp only [parityV,mem_union] at hu hv
  rcases hu with (ux|uy)|uz <;> rcases hv with (vx|vy)|vz
  · rw [parity_on_large ux vx,parity_on_large vx ux]
    exact (large_obstruction t pos).1 u ux v vx
  · simp [parityEdge,tagX ux,tagY vy]
  · simp [parityEdge,tagX ux,tagZ vz]
  · simp [parityEdge,tagY uy,tagX vx]
  · have sub : block (7*t+1) 1 ⊆ whole (7*t+1) :=
      subset_union_right.trans subset_union_left
    have no := oriented_whole (7*t+1) u.1 (sub (mem_product.mp uy).1)
      v.1 (sub (mem_product.mp vy).1)
    simp only [parityEdge,tagY uy,tagY vy]
    exact fun a b => no a.2 b.2
  · simp [parityEdge,tagY uy,tagZ vz]
  · simp [parityEdge,tagZ uz,tagX vx]
  · simp [parityEdge,tagZ uz,tagY vy]
  · simp [parityEdge,tagZ uz,tagZ vz]

private theorem y_internal (hy : y ∈ parityY t) :
    (out (parityEdge t) (parityY t) y).card = 7*t+1 := by
  have eq : out (parityEdge t) (parityY t) y =
      out (edge (7*t+1)) (block (7*t+1) 1) y.1 ×ˢ {y.2} := by
    ext v
    constructor
    · intro h
      obtain ⟨hv,e⟩ := mem_filter.mp h
      simp only [parityEdge,tagY hy,tagY hv] at e
      exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hv).1,e.2⟩,mem_singleton.mpr e.1.symm⟩
    · intro h
      obtain ⟨a,b⟩ := mem_product.mp h
      have same := mem_singleton.mp b
      have hv : v ∈ parityY t :=
        mem_product.mpr ⟨(mem_filter.mp a).1,same.symm ▸ (mem_product.mp hy).2⟩
      refine mem_filter.mpr ⟨hv,?_⟩
      simp only [parityEdge,tagY hy,tagY hv]
      exact ⟨same.symm,(mem_filter.mp a).2⟩
  rw [eq,card_product,card_singleton,mul_one]
  exact (block_regular (7*t+1) 1 y.1 (mem_product.mp hy).1).1

private theorem xy_count (hx : x ∈ large t) :
    (out (parityEdge t) (parityY t) x).card = 21*t+4 := by
  have nc : ∀ a : Fin 4, (copies.filter (fun b => a.val % 2 = bit b)).card = 1 := by decide
  have eq : out (parityEdge t) (parityY t) x =
      block (7*t+1) 1 ×ˢ copies.filter (fun b => x.2.1.val % 2 = bit b) := by
    ext v
    rw [out,mem_filter,mem_product,mem_filter,← and_assoc,← mem_product]
    exact and_congr_right fun hv => by simp [parityEdge,tagX hx,tagY hv,bit]
  rw [eq,card_product,nc,block,card_product,card_range,card_singleton]
  omega

private theorem yx_count (hy : y ∈ parityY t) :
    (out (parityEdge t) (large t) y).card = 24*t+8 := by
  have nc : ∀ a : Fin 4, ((univ : Finset Seed).filter (fun b => bit b ≠ a.val % 2)).card = 8 := by
    decide
  have eq : out (parityEdge t) (large t) y =
      block t 0 ×ˢ (univ : Finset Seed).filter (fun b => bit b ≠ y.2.1.val % 2) := by
    ext v
    rw [out,mem_filter,mem_product,mem_filter,← and_assoc,← mem_product]
    exact and_congr_right fun hv => by simp [parityEdge,tagY hy,tagX hv,bit]
  rw [eq,card_product,nc,block,card_product,card_range,card_singleton]
  omega

private theorem split_degree (hx : x ∈ parityV t) :
    (out (parityEdge t) (parityV t) x).card =
      (out (parityEdge t) (large t) x).card + (out (parityEdge t) (parityY t) x).card := by
  have empty : out (parityEdge t) (parityZ t) x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨hz,edge⟩ := mem_filter.mp hz
    simp only [parityV,mem_union] at hx
    rcases hx with (a|b)|c
    · simp [parityEdge,tagX a,tagZ hz] at edge
    · simp [parityEdge,tagY b,tagZ hz] at edge
    · simp [parityEdge,tagZ c,tagZ hz] at edge
  unfold out parityV at *
  rw [filter_union,empty,union_empty,filter_union,
    card_union_of_disjoint (disjoint_filter_filter (disXY t))]

/-- The three degree counts are exact for the displayed orientation. -/
theorem parity_degrees (pos : 0 < t) :
    (∀ x ∈ large t, (out (parityEdge t) (parityV t) x).card = 37*t+9) ∧
    (∀ y ∈ parityY t, (out (parityEdge t) (parityV t) y).card = 31*t+9) ∧
    (∀ z ∈ parityZ t, (out (parityEdge t) (parityV t) z).card = 90*t+24) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have eq : out (parityEdge t) (large t) x = out (largeEdge t) (large t) x :=
      filter_congr fun _ hy => parity_on_large hx hy
    have g := (large_obstruction t pos).2.2.2.1 x hx
    have xv : x ∈ parityV t := mem_union_left _ (mem_union_left _ hx)
    rw [split_degree xv,eq,g.1,xy_count hx]
    omega
  · intro y hy
    have yv : y ∈ parityV t := mem_union_left _ (mem_union_right _ hy)
    rw [split_degree yv,yx_count hy,y_internal hy]
    omega
  · intro z hz
    have zv : z ∈ parityV t := mem_union_right _ hz
    have ex : out (parityEdge t) (large t) z = large t :=
      filter_true_of_mem fun _ hx => by simp [parityEdge,tagZ hz,tagX hx]
    have ey : out (parityEdge t) (parityY t) z = parityY t :=
      filter_true_of_mem fun _ hy => by simp [parityEdge,tagZ hz,tagY hy]
    rw [split_degree zv,ex,ey,large_order,ycard]
    omega

/-- The construction supplies actual graphs at every positive index.
The last implication applies the theorem for arbitrary cross edges. -/
theorem parity_realization (t : ℕ) (pos : 0 < t) :
    Oriented (parityEdge t) (parityV t) ∧ MinThird (parityEdge t) (parityV t) ∧
    ¬ Free (parityEdge t) (parityV t) := by
  have o := parity_oriented pos
  have deg : MinThird (parityEdge t) (parityV t) := by
    obtain ⟨a,b,c⟩ := parity_degrees pos
    intro v hv
    rw [parity_order]
    simp only [parityV,mem_union] at hv
    rcases hv with (hx|hy)|hz
    · rw [a v hx]
      omega
    · rw [b v hy]
      omega
    rw [c v hz]
    omega
  exact ⟨o,deg,triangle_large_extension pos (disXY t) (disZ t) (ycard t) (zcard t)
    (fun _ hx _ hy => parity_on_large hx hy) (fun _ hy => (y_internal hy).le) o deg⟩

end CH.Example

#print axioms CH.Example.parity_on_large
#print axioms CH.Example.parity_order
#print axioms CH.Example.parity_degrees
#print axioms CH.Example.parity_realization
