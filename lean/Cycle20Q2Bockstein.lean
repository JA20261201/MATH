import Std

/-! Finite, kernel-evaluated coefficient certificates for the signed ternary
swap. This module verifies tables, not the geometric, localization or
all-lifts theorems themselves. No native evidence oracle or problem-specific axioms. -/
namespace Cycle20.Q2Bockstein

def three := List.range 3
def code (x y z : Nat) := 9*x+3*y+z
def slot (v k : Nat) := if k=0 then v/9 else if k=1 then v/3%3 else v%3
def repl (v k u : Nat) :=
  code (if k=0 then u else slot v 0) (if k=1 then u else slot v 1)
    (if k=2 then u else slot v 2)
def diag (a : Nat) := code a a a
def nPt (k a : Nat) :=
  let t := if k=0 then (a+2)%3 else if k=1 then a else (a+1)%3
  code ((t+1)%3) t ((t+2)%3)
def cPt (k l : Nat) :=
  let t := if k=0 then (l+1)%3 else if k=1 then l else (l+2)%3
  code ((t+2)%3) t ((t+1)%3)

def edgeTriples : List (Nat × Nat × Nat) := three.flatMap fun k =>
  three.flatMap fun a => three.map fun u => (k,a,u)
def inCycle (vs : List Nat) (k a u : Nat) : Bool :=
  vs.contains (repl (diag a) k u) && vs.contains (repl (nPt k a) k u)
def bit (v : Nat) : Nat := 1 <<< v
def mask (vs : List Nat) := vs.foldl (fun b v => b ^^^ bit v) 0
/-- Each of the 27 parity coefficients is represented by its own bit. -/
def rowCorr (members : List Nat) (k a u : Nat) : Nat :=
  three.foldl (fun acc l =>
    if members.contains (repl (cPt k l) k u) then
      acc ^^^ bit (repl (diag a) k l) ^^^ bit (repl (nPt k a) k l)
    else acc) 0
def cycCorr (vs members : List Nat) : Nat :=
  edgeTriples.foldl (fun acc (k,a,u) =>
    if inCycle vs k a u then acc ^^^ rowCorr members k a u else acc) 0

def central : List Nat := [0,7,11,13,21,26]
def tris : List (List Nat) := [[1,20,22],[2,4,23],[3,8,14],[6,12,17],[9,16,24],[10,18,25]]
def isolates : List (List Nat) := [[5],[15],[19]]
def comps := [central] ++ tris ++ isolates
def squares : List (List Nat) := [[0,13,7,11],[0,13,7,21],[0,26,7,11],[0,26,7,21]]
def lens (vs : List Nat) :=
  (edgeTriples.filter fun (k,a,u) => inCycle vs k a u).length

theorem cycle_lengths : (tris ++ squares).map lens = [3,3,3,3,3,3,4,4,4,4] := by decide
def permutation : List Nat := [4,3,0,5,2,1]

set_option maxRecDepth 8192 in
/-- Exact symbolic identities, simultaneously for all 27 bits of f. -/
theorem triangle_coeff_masks : tris.map (fun vs => comps.map (cycCorr vs)) =
    permutation.map (fun j => (List.range 10).map (fun i => if i=j+1 then mask central else 0)) := by decide

def squareMasks : List (List Nat) :=
  [ [[0,7],[11,13],[0,7,11,13]],
    [[0,7,13,21],[0,21],[7,13]],
    [[0,7,11,26],[7,26],[0,11]],
    [[0,7],[0,7,21,26],[21,26]] ].map fun row => row.map mask

set_option maxRecDepth 8192 in
theorem square_isolate_coeff_masks : squares.map (fun vs => isolates.map (cycCorr vs)) = squareMasks := by decide

def atBit (v i : Nat) := (v >>> i) % 2
def parity (v : Nat) := ((List.range 6).map (atBit v)).sum % 2
/-- Kernel sizes of the homogeneous six triangle equations for s=0 and 1. -/
def triKernelCount (s : Nat) := ((List.range 64).filter fun v =>
  (List.range 6).all fun i => atBit v i == s * atBit v (permutation.getD i 0)).length
theorem triangle_solution_counts : [triKernelCount 0,triKernelCount 1] = [1,4] := by decide

def isoRows (v : Nat) : List Nat :=
  let a:=atBit v 0; let b:=atBit v 1; let c:=atBit v 2
  let d:=atBit v 3; let e:=atBit v 4; let g:=atBit v 5
  let pack := fun x y z : Nat => x+2*y+4*z
  [pack (a^^^b) (c^^^d) (a^^^b^^^c^^^d), pack (a^^^b^^^d^^^e) (a^^^e) (b^^^d),
   pack (a^^^b^^^c^^^g) (b^^^g) (a^^^c), pack (a^^^b) (a^^^b^^^e^^^g) (e^^^g)]

/-- Two distinct nonzero binary vectors are independent over F₂. -/
theorem square_rows_independent_if_odd :
    (List.range 64).all (fun v => parity v == 0 || (isoRows v).any (fun a =>
      (isoRows v).any (fun b => a != 0 && b != 0 && a != b))) = true := by decide

def distinct3 (i j k : Nat) : Bool := i != j && j != k && i != k
/-- Exterior flattening mod two; row (h,k), col (i,l), h omitted exterior letter. -/
def kEntry (r c : Nat) : Nat :=
  let h:=r/3; let k:=r%3; let i:=c/3; let l:=c%3
  ((three.filter fun j => distinct3 i j h && distinct3 j l k).length)%2
def rowBits (r : Nat) := (List.range 8).foldl (fun n c => n + kEntry r c * bit c) 0

theorem koszul_odd_minor : (List.range 8).map rowBits = [16,8,64,2,1,128,4,32] := by decide

def signedLetter (s t : Int) (i : Nat) : Int :=
  if i=0 then 1 else if i=1 then s else t
def term (s t : Int) (v : Nat) : Int :=
  s*t*signedLetter s t (slot v 0)*signedLetter s t (slot v 1)*signedLetter s t (slot v 2)
def fourfold (v : Nat) := term 1 1 v+term 1 (-1) v+term (-1) 1 v+term (-1) (-1) v

theorem four_cube_cells : (List.range 27).map fourfold = (List.range 27).map
    (fun v => if distinct3 (slot v 0) (slot v 1) (slot v 2) then (4:Int) else 0) := by decide

end Cycle20.Q2Bockstein

#print axioms Cycle20.Q2Bockstein.cycle_lengths
#print axioms Cycle20.Q2Bockstein.triangle_coeff_masks
#print axioms Cycle20.Q2Bockstein.square_isolate_coeff_masks
#print axioms Cycle20.Q2Bockstein.triangle_solution_counts
#print axioms Cycle20.Q2Bockstein.square_rows_independent_if_odd
#print axioms Cycle20.Q2Bockstein.koszul_odd_minor
#print axioms Cycle20.Q2Bockstein.four_cube_cells
