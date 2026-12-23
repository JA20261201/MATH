import CHSharp
import CHLift
import CHSpreadExample

/-! Recover the whole three-layer family via the distributed degree test. -/

open Finset
open scoped Classical
noncomputable section
namespace CH.Example

/-- Apply the general three-part criterion to the same partition on which
the two previous numerical tests fail. Does not use the explicit triangles. -/
theorem detected (r : ℕ) (hr : 1 ≤ r) : ¬ Free (edge r) (whole r) := by
  let I := range 3
  let D := fun i j : ℕ => j = (i+1)%3
  have cover : I.biUnion (block r) = whole r := by
    ext v
    rw [mem_biUnion, mem_whole]
    constructor
    · rintro ⟨i,hi,hv⟩
      simp only [block, mem_product, mem_range, mem_singleton] at hv
      exact ⟨hv.1, hv.2.symm ▸ mem_range.mp hi⟩
    · rintro ⟨x,y⟩
      exact ⟨v.2, mem_range.mpr y, mem_product.mpr ⟨mem_range.mpr x, mem_singleton_self _⟩⟩
  have pair : (I : Set ℕ).PairwiseDisjoint (block r) := by
    intro i _ j _ ne
    refine disjoint_left.mpr fun v hi hj => ne ?_
    exact (mem_singleton.mp (mem_product.mp hi).2).symm.trans
      (mem_singleton.mp (mem_product.mp hj).2)
  refine triangle_distributed_three (D := D) cover pair (fun i _ => by simp [block])
    (oriented_whole r) (minThird_whole r) (fun i _ => block_vt r i)
    (fun i _ => block_regular r i) ?_ ?_ ?_ (card_range 3)
  · intro i _ j _ v hv
    rw [to_block r i j v hv]
    by_cases h : j = (i+1)%3 <;> simp [D, h]
  · intro i _ j _ h v hv
    rw [to_block r i j v hv, ite_eq_left h]
    omega
  · intro i _ j _ h A sa B sb
    exact spread_next r i j hr h sa sb

end CH.Example

#print axioms CH.Example.detected
