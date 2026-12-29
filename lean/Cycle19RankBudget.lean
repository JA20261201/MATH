import Std

/-! Exact integer certificates for the smallest-dimensional counterexample to
an unrestricted Frobenius rank-budget surrogate. Rank and torsion deductions
from these certificates are made in the accompanying written argument. -/
namespace Cycle19.RankBudget

def A : List (List Int) := [[0,0,0,-1],[0,0,0,-1],[-1,0,-2,-4],[-1,-1,-4,-9]]
def v : List Int := [1,1,5,11]
def w : List Int := [-2,-2,1,0]
def C : List (List Int) := [[11,0,0,-1],[0,11,0,-1],[-1,0,9,-4],[-1,-1,-4,2]]

def dot (a b : List Int) : Int := ((a.zip b).map fun (x,y) => x*y).sum
def mv (M : List (List Int)) (u : List Int) : List Int := M.map fun a => dot a u
def normSq (M : List (List Int)) : Int := (M.flatten.map fun x => x*x).sum
def det3 (a b c d e f g h i : Int) : Int := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem norm_counterexample : normSq A = 11*11+1 := by decide
theorem right_shifted_kernel : mv A v = v.map (fun x => -11*x) ∧ mv C v = [0,0,0,0] := by decide
theorem right_kernel : mv A w = [0,0,0,0] := by decide
theorem A_minor : det3 0 0 (-1) 0 (-2) (-4) (-1) (-4) (-9) = 2 := by decide
theorem C_minors : det3 11 0 (-1) 0 9 (-4) (-1) (-4) 2 = 13 ∧
    det3 11 0 (-1) 0 9 (-4) (-1) (-4) 2 * 7 - 9 * 10 = 1 := by decide
-- Another actual 3x3 minor, deleting row 2 and column 2 (one-based).
theorem C_second_minor : det3 11 0 (-1) (-1) 9 (-4) (-1) (-4) 2 = 9 := by decide

end Cycle19.RankBudget
#print axioms Cycle19.RankBudget.norm_counterexample
#print axioms Cycle19.RankBudget.right_shifted_kernel
#print axioms Cycle19.RankBudget.right_kernel
#print axioms Cycle19.RankBudget.A_minor
#print axioms Cycle19.RankBudget.C_minors
#print axioms Cycle19.RankBudget.C_second_minor
