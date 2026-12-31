import Std
namespace Cycle14DiagonalBoundary
abbrev V := Rat × Rat
def B (x y : V) : Rat := x.1 * y.1 - x.2 * y.2
def n (x : V) : V := (x.1 - x.2, x.1 - x.2)
theorem bilinear_moves (x y : V) : B (n x) y = B x (n y) := by
  unfold B n
  dsimp
  grind
theorem nilsquare (x : V) : n (n x) = (0,0) := by
  simp [n]; grind
theorem nonzero : n ((1,0) : V) ≠ (0,0) := by
  intro h
  have h' := congrArg Prod.fst h
  change (1:Rat) - 0 = 0 at h'
  grind
theorem separates_left (x y : V) (h : ∀ z : V, B x z = B y z) : x = y := by
  have h1 := h (1,0)
  have h2 := h (0,1)
  apply Prod.ext
  · unfold B at h1
    dsimp at h1
    grind
  · unfold B at h2
    dsimp at h2
    grind
#print axioms separates_left
#print axioms bilinear_moves
#print axioms nilsquare
#print axioms nonzero
end Cycle14DiagonalBoundary
