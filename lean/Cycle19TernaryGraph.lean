import Std

/-! An exact finite constraint graph for the negative F3 signed swap.
The connecting theorem to complex border rank and congruence of annihilator
minors is a written argument, not asserted by this finite graph module. -/
namespace Cycle19.TernaryGraph

def code (x y z : Nat) : Nat := 9*x+3*y+z

def edge (a b : Nat) : Nat × Nat := (min a b,max a b)

def raw : List (Nat × Nat) := (List.range 3).flatMap fun z =>
    (List.range 3).flatMap fun u => [
      edge (code z z u) (code ((z+2)%3) ((z+1)%3) u),
      edge (code z u z) (code ((z+1)%3) u ((z+2)%3)),
      edge (code u z z) (code u ((z+2)%3) ((z+1)%3))]

def a : List Nat := [0,13,26]
def b : List Nat := [11,7,21]
def triangles : List (Nat × Nat × Nat) := [(1,20,22),(2,4,23),(3,8,14),(6,12,17),(9,24,16),(10,18,25)]
def isolated : List Nat := [5,15,19]
def graph : List (Nat × Nat) := (a.flatMap fun x => b.map fun y => edge x y) ++
  triangles.flatMap fun (x,y,z) => [edge x y,edge y z,edge z x]
def leEdge (x y : Nat × Nat) : Bool := x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)

def insertSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y::ys => if le x y then x::y::ys else y :: insertSorted le x ys

def sort {α : Type} (le : α → α → Bool) (l : List α) : List α := l.foldr (insertSorted le) []

theorem graph_edges : sort leEdge raw = sort leEdge graph := by decide

theorem complete_partition : sort (fun x y => x ≤ y) (a ++ b ++ (triangles.flatMap fun (x,y,z) => [x,y,z]) ++ isolated) = List.range 27 := by decide

theorem count_edges : raw.length = 27 := by decide

theorem triangle_det : (1:Int)*(1*1-1*0)-1*(0*1-1*1)+0*(0*0-1*1)=2 := by decide


def lev (i j k : Nat) : Int :=
  if i = j ∨ j = k ∨ i = k then 0 else
  if (i=0 ∧ j=1 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨ (i=2 ∧ j=0 ∧ k=1) then 1 else -1

def diag (i j k : Nat) : Int := if i=j ∧ j=k then 1 else 0

def vecU (i : Nat) : Int := if i=2 then 0 else 1
def vecV (i : Nat) : Int := if i=0 then 0 else 1
def vecW (i : Nat) : Int := if i=1 then 0 else 1

def four (i j k : Nat) : Int := 1 - (vecU i*vecV j*vecW k + vecV i*vecW j*vecU k + vecW i*vecU j*vecV k)

def rawTensor (i j k d : Nat) : Int :=
  let x := i
  let y := (j+1)%3
  let z := (k+2)%3
  if z ≠ (2*x+3-y)%3 then 0 else
  let word := (x+3-y)%3
  if word=2 then (if d=2 then 2 else 0)
  else if d=word then 1 else if d=1-word then -1 else 0

def seven (i j k d : Nat) : Int :=
  (if d=0 then 1 else if d=1 then -1 else 0)*four i j k +
  (if d=0 then -1 else if d=1 then 1 else 2)*diag i j k

def triples : List (Nat × Nat × Nat) := (List.range 3).flatMap fun i =>
  (List.range 3).flatMap fun j => (List.range 3).map fun k => (i,j,k)
def cells : List (Nat × Nat × Nat × Nat) := triples.flatMap fun (i,j,k) =>
  (List.range 3).map fun d => (i,j,k,d)

theorem four_identity : triples.map (fun (i,j,k) => four i j k) =
    triples.map (fun (i,j,k) => diag i j k-lev i j k) := by decide

theorem seven_identity : cells.map (fun (i,j,k,d) => rawTensor i j k d) =
    cells.map (fun (i,j,k,d) => seven i j k d) := by decide

end Cycle19.TernaryGraph
#print axioms Cycle19.TernaryGraph.graph_edges
#print axioms Cycle19.TernaryGraph.complete_partition
#print axioms Cycle19.TernaryGraph.count_edges
#print axioms Cycle19.TernaryGraph.triangle_det
#print axioms Cycle19.TernaryGraph.four_identity
#print axioms Cycle19.TernaryGraph.seven_identity
