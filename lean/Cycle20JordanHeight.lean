import Cycle19RankBudget

/-! Exact integer checks of the d = 11 control for the maximal-power
bound. These do not assert the general Jordan or torsion theorem. -/
namespace Cycle20.JordanHeight
open Cycle19.RankBudget

def mul4 (L R : List (List Int)) : List (List Int) :=
  (List.range 4).map fun i => (List.range 4).map fun j =>
    ((List.range 4).map fun k => L[i]![k]! * R[k]![j]!).sum

def endpoint : List (List Int) := mul4 (mul4 A A) C

theorem terminal_product :
    endpoint = [[-2,2,0,0],[-2,2,0,0],[1,-1,0,0],[0,0,0,0]] := by decide

theorem terminal_norm : normSq endpoint = 18 := by decide

theorem terminal_norm_range :
    0 < normSq endpoint ∧ 4 * normSq endpoint < 11*11 := by decide

def cube : List (List Int) := mul4 (mul4 A A) A

theorem primitive_cube_coordinate : cube[0]![0]! = -13 ∧ Nat.gcd 13 (11^3) = 1 := by decide

end Cycle20.JordanHeight

#print axioms Cycle20.JordanHeight.terminal_product
#print axioms Cycle20.JordanHeight.terminal_norm
#print axioms Cycle20.JordanHeight.terminal_norm_range
#print axioms Cycle20.JordanHeight.primitive_cube_coordinate
