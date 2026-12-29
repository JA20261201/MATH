import Std

/-!
# Progression-free slopes in a ternary digit cube

This module establishes that the three pair projections of the exterior
construction cannot form a spurious triangle. Digits are genuine elements
of the additive group `Fin 3`. The result is pointwise for every coordinate
type, not an enumeration of a few vector-space sizes. The four-tensor
border-rank obstruction and arbitrary-lift argument are *not* asserted here.
-/
namespace Cycle20.ProgressionFree

def Bit (a : Fin 3) : Prop := a = 0 ∨ a = 1

instance (a : Fin 3) : Decidable (Bit a) := inferInstanceAs (Decidable (a = 0 ∨ a = 1))

theorem digit :
    ∀ a b c : Fin 3, Bit a → Bit b → Bit c → a + b + c = 0 → a = b ∧ b = c := by
  decide

theorem cube {ι : Type u} (a b c : ι → Fin 3)
    (ha : ∀ j, Bit (a j)) (hb : ∀ j, Bit (b j)) (hc : ∀ j, Bit (c j))
    (h : ∀ j, a j + b j + c j = 0) : a = b ∧ b = c := by
  exact ⟨funext fun j => (digit _ _ _ (ha j) (hb j) (hc j) (h j)).1,
    funext fun j => (digit _ _ _ (ha j) (hb j) (hc j) (h j)).2⟩

private theorem diffCycle :
    ∀ x y z : Fin 3, (y-x)+(x-z)+(z-y) = 0 := by decide

private theorem reconstruct :
    ∀ x y z : Fin 3, y-x = x-z → y = x + (y-x) ∧ z = x - (y-x) := by decide

/-- Pair-compatible tuples in a single exterior block are exactly its
retained triples, in the direction needed to rule out spurious triangles. -/
theorem noSpuriousTriangle {ι : Type u} (x y z : ι → Fin 3)
    (hxy : ∀ j, Bit (y j - x j)) (hxz : ∀ j, Bit (x j - z j))
    (hyz : ∀ j, Bit (z j - y j)) :
    ∃ a : ι → Fin 3, (∀ j, Bit (a j)) ∧
      ∀ j, y j = x j + a j ∧ z j = x j - a j := by
  obtain ⟨h, _⟩ := cube (fun j => y j - x j) (fun j => x j - z j)
    (fun j => z j - y j) hxy hxz hyz (fun j => diffCycle _ _ _)
  exact ⟨fun j => y j - x j, hxy, fun j => reconstruct _ _ _ (congrFun h j)⟩

end Cycle20.ProgressionFree

#print axioms Cycle20.ProgressionFree.digit
#print axioms Cycle20.ProgressionFree.cube
#print axioms Cycle20.ProgressionFree.noSpuriousTriangle

