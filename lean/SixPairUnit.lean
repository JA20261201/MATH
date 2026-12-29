import Std

/-! Eight actual four-slot products, six unimodular product bases and
five unit incidence minors. All finite computations below use kernel reduction.
The proof relating the integer operations to rank is given in SixPair.md. -/

namespace SixPair
set_option maxHeartbeats 16000000
set_option maxRecDepth 30000
private abbrev Vec := List Int
private abbrev Mat := List Vec
private def digits (x : Nat) := [x / 27, x / 9 % 3, x / 3 % 3, x % 3]
private def pairs : List (List Nat) := [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
private def coords (s : Nat) (v : List Nat) : Nat :=
  3 * v[pairs[s]![0]!]! + v[pairs[s]![1]!]!
private def val4 (F : List Mat) (w : Vec) (n : Nat) : Int :=
  let v := digits n
  ((List.range 8).map fun i =>
    w[i]! * F[0]![v[0]!]![i]! * F[1]![v[1]!]![i]! *
    F[2]![v[2]!]![i]! * F[3]![v[3]!]![i]!).sum
private def factors : List Mat := [[[1,0,0,-1,1,0,-1,1],[0,1,0,1,0,1,1,-1],[0,0,1,0,-1,1,1,-1]],[[0,0,1,1,0,-1,-1,0],[0,1,-1,-1,-1,-1,0,0],[1,-1,0,1,0,0,-1,-1]],[[1,-1,1,1,0,-1,-1,0],[-1,1,1,0,1,0,1,0],[0,0,-1,-1,0,0,-1,-1]],[[0,1,0,-1,1,-1,0,-1],[1,-1,0,1,-1,0,1,1],[0,0,-1,0,1,0,-1,-1]]]
private def weights : Vec := [-1,-1,-1,1,-1,1,1,1]
private def target : Vec := [1,-2,1,0,1,-1,-1,0,1,-1,1,0,1,-1,1,1,-1,0,1,-3,1,0,2,-1,-2,1,0,-2,2,-1,0,-1,1,1,0,-1,1,-2,0,-1,1,0,-1,1,0,-2,3,-1,1,-2,1,2,-1,0,-1,1,0,0,-1,2,0,1,-2,-1,0,-1,-1,1,-2,0,0,1,0,1,-1,0,-1,1,1,0,0]
private def change : List Mat := [[[0,1,0],[1,0,1],[1,1,0]],[[0,0,1],[0,1,0],[1,0,0]],[[0,0,1],[0,1,0],[1,1,1]],[[0,0,1],[0,1,1],[1,1,0]]]
private def sparse : Vec := [0,-1,1,1,-1,-1,0,0,1,0,1,0,0,1,0,0,0,-1,-1,-1,1,1,0,-1,-1,0,0,0,1,0,0,1,1,0,0,0,1,0,0,-1,-1,0,-1,-1,-1,-1,0,0,1,1,0,1,1,-1,0,0,0,0,0,1,0,0,0,0,0,0,1,1,0,1,0,-1,0,0,0,0,0,0,0,0,-1]
private def dot (x y : Vec) : Int := ((x.zip y).map fun p => p.1*p.2).sum
private def tr (m : Mat) (n : Nat) : Mat :=
  (List.range n).map fun i => m.map fun row => row[i]!
private def mul (x y : Mat) (n : Nat) : Mat :=
  let yt := tr y n
  x.map fun row => yt.map fun col => dot row col
private def det3 (m : Mat) : Int :=
  m[0]![0]! * (m[1]![1]! * m[2]![2]! - m[1]![2]! * m[2]![1]!) -
  m[0]![1]! * (m[1]![0]! * m[2]![2]! - m[1]![2]! * m[2]![0]!) +
  m[0]![2]! * (m[1]![0]! * m[2]![1]! - m[1]![1]! * m[2]![0]!)

theorem eightProducts : (List.range 81).map (val4 factors weights) = target := by decide
theorem unimodularChange : change.map det3 = [1,-1,-1,-1] := by decide
theorem sparseProducts : (List.range 81).map (val4
    ((change.zip factors).map fun p => mul p.1 p.2 8) weights) = sparse := by decide
theorem sparseSupport : (sparse.filter (· != 0)).length = 36 ∧
    sparse.all (fun x => x.natAbs ≤ 1) = true := by decide

private def rows : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,6,7,8],[0,1,2,3,4,5,8],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6]]
private def cols : List (List Nat) := [[0,1,2,3,4,5,6],[0,1,2,3,4,5,6],[0,1,2,3,4,5,6],[0,1,2,3,4,5,8],[0,1,2,3,6,7,8],[0,1,2,3,4,5,6]]
private def cutInverse : List Mat := [[[-1,0,0,-1,0,0,0],[-1,0,0,0,-1,-1,0],[1,1,-1,1,-1,-2,0],[-1,0,1,-1,0,1,0],[-2,2,0,1,-1,-3,-1],[-1,1,0,0,0,-1,0],[0,2,-1,1,0,-2,-1]],[[-1,-1,-2,0,0,-2,-3],[-1,0,0,-1,1,-1,-1],[0,1,1,-1,1,0,0],[0,1,1,0,-1,2,2],[-1,-1,1,-1,0,0,1],[0,0,1,-1,1,-1,0],[1,2,1,0,0,2,2]],[[0,1,0,-1,0,-1,0],[-2,-1,3,0,0,3,1],[-1,-1,3,1,0,2,1],[0,-1,0,0,-1,0,0],[0,0,1,0,0,1,0],[1,-2,2,2,-1,1,1],[-1,-1,0,0,0,1,0]],[[0,-2,-1,0,0,1,-1],[1,-1,-1,-1,0,-2,-1],[0,3,3,0,1,2,0],[-1,0,1,0,0,2,0],[0,0,0,-1,0,-1,0],[-1,3,2,0,1,1,1],[0,1,1,0,0,1,0]],[[-1,-1,0,0,-1,0,1],[-1,0,1,1,-1,0,2],[-2,0,1,1,1,1,1],[0,-1,-1,0,-1,-1,0],[0,1,1,-1,0,1,0],[-2,-1,0,2,0,-1,2],[-3,-1,0,2,1,0,2]],[[-1,-1,1,-1,-2,-1,0],[0,0,1,0,2,1,2],[0,0,-1,1,0,0,-1],[-1,0,1,-1,1,0,1],[0,-1,-1,0,-1,0,0],[0,-1,-2,1,-3,-1,-2],[0,0,0,0,-1,0,-1]]]
private def basisInverse : List Mat := [[[-1,-1,0,0,0,-1,1],[0,0,0,0,-1,0,0],[1,0,0,0,0,0,0],[0,0,0,1,1,-1,1],[0,0,-1,-1,-1,0,-1],[0,-1,-1,-1,-1,0,-1],[0,0,1,0,0,0,0]],[[-1,0,-1,-1,0,-2,1],[-2,0,-1,-1,0,-2,1],[-1,1,-1,0,0,-2,1],[0,-1,0,0,0,0,0],[0,1,0,0,0,-1,0],[-2,0,-1,-1,-1,-2,1],[-2,1,-2,-1,-1,-3,1]],[[1,1,0,1,0,0,0],[1,0,0,0,0,0,0],[0,-1,-1,-1,1,0,0],[0,0,0,0,0,-1,0],[0,-1,0,0,0,-1,0],[-1,-2,0,-1,1,-1,-1],[0,0,-1,0,0,0,0]],[[1,-1,0,1,1,-1,0],[1,0,-1,-1,1,1,1],[1,-1,-1,-1,1,1,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],[[1,1,-1,-1,0,1,-1],[0,2,-1,0,0,0,0],[0,1,-1,0,0,0,0],[0,0,0,1,0,0,2],[0,0,0,1,-1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],[[1,0,0,0,0,0,0],[0,0,1,1,-1,1,1],[0,-1,1,1,-1,1,1],[0,0,0,1,0,0,0],[0,0,0,1,-1,1,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]]]
private def normals : List Mat := [[[-1,1,0,-2,0,0,1,1,0],[1,0,0,1,-1,-1,0,0,1]],[[-1,-1,-2,1,1,0,-1,-1,-2],[0,0,1,0,0,1,0,0,0]],[[0,0,-1,1,1,0,-1,0,0],[0,0,1,0,0,0,0,-1,0]],[[0,-1,-1,0,0,0,-1,-1,0],[-1,3,3,0,0,1,1,0,-1]],[[-1,-2,-1,0,1,0,0,1,0],[2,2,1,-2,-1,1,-1,0,1]],[[0,0,1,0,1,0,2,1,0],[0,1,0,0,1,1,-1,0,1]]]
private def basisFactors : List (List (Vec × Vec)) := [
  [([1,0,0],[0,0,1]),([0,1,0],[0,1,-1]),([0,0,1],[1,-1,0]),([-1,1,0],[1,-1,1]),([1,0,-1],[0,-1,0]),([0,1,1],[-1,-1,0]),([-1,1,1],[-1,0,-1])],
  [([1,0,0],[1,-1,0]),([0,1,0],[-1,1,0]),([0,0,1],[1,1,-1]),([-1,1,0],[1,0,-1]),([1,0,-1],[0,1,0]),([0,1,1],[-1,0,0]),([-1,1,1],[-1,1,-1])],
  [([1,0,0],[0,1,0]),([0,1,0],[1,-1,0]),([0,0,1],[0,0,-1]),([-1,1,0],[-1,1,0]),([1,0,-1],[1,-1,1]),([0,1,1],[-1,0,0]),([-1,1,1],[0,1,-1])],
  [([1,-1,0],[1,1,-1]),([1,0,0],[0,1,-1]),([1,-2,1],[1,0,-1]),([0,1,0],[1,0,0]),([0,1,0],[0,1,0]),([0,1,1],[0,0,1]),([0,0,1],[1,-1,1])],
  [([1,1,-1],[1,0,-1]),([1,0,1],[0,1,-1]),([1,0,0],[0,1,-2]),([0,1,-2],[1,0,0]),([0,1,-1],[1,-1,0]),([0,1,-1],[0,0,1]),([0,0,1],[1,0,1])],
  [([1,0,0],[1,0,0]),([1,0,1],[0,1,-1]),([1,-1,1],[0,1,0]),([0,1,0],[1,0,0]),([0,1,1],[1,-1,1]),([0,1,-1],[0,0,1]),([0,0,1],[1,-2,1])]]
private def flatEntry (s r c : Nat) : Int :=
  let a := r / 3
  let b := r % 3
  let u := c / 3
  let v := c % 3
  let idx := match s with
    | 0 => 27*a+9*b+3*u+v
    | 1 => 27*a+9*u+3*b+v
    | 2 => 27*a+9*u+3*v+b
    | 3 => 27*u+9*a+3*b+v
    | 4 => 27*u+9*a+3*v+b
    | _ => 27*u+9*v+3*a+b
  target[idx]!
private def ident (n : Nat) : Mat :=
  (List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0
private def zeroMat (m n : Nat) : Mat := List.replicate m (List.replicate n 0)
private def basis (s : Nat) : Mat :=
  basisFactors[s]!.map fun p => p.1.flatMap fun a => p.2.map fun b => a*b
private def full (s : Nat) : Mat :=
  (List.range 9).map fun i => (List.range 9).map (flatEntry s i)
private def checkCut (s : Nat) : Bool :=
  let m := rows[s]!.map fun i => cols[s]!.map (flatEntry s i)
  mul m cutInverse[s]! 7 == ident 7
private def checkBasis (s : Nat) : Bool :=
  let b := basis s
  let u := b.map fun v => rows[s]!.map fun i => v[i]!
  mul u basisInverse[s]! 7 == ident 7 &&
    mul normals[s]! (tr b 9) 7 == zeroMat 2 7
private def checkNormals (s : Nat) : Bool :=
  let free := (List.range 9).filter fun i => !(rows[s]!.contains i)
  let m := normals[s]!.map fun f => free.map fun i => f[i]!
  (m == ident 2 || m == [[-1,0],[0,-1]]) &&
    mul normals[s]! (full s) 9 == zeroMat 2 9

theorem sixCharts : (List.range 6).all checkCut = true := by decide
theorem sixNormalPairs : (List.range 6).all checkNormals = true := by decide
theorem sixSimpleBases : (List.range 6).all checkBasis = true := by decide

#print axioms eightProducts
#print axioms unimodularChange
#print axioms sparseProducts
#print axioms sparseSupport
#print axioms sixCharts
#print axioms sixNormalPairs
#print axioms sixSimpleBases

/-- J=0,1,2,3 omits slot J. J=4 keeps all four. The triples
have pair lists (01,02,12) in their induced order. -/
private def triplePairs : List (List Nat) := [[3,4,5],[1,2,5],[0,2,4],[0,1,3]]
private def inc (J r c : Nat) : Int :=
  if J == 4 then
    let s := r / 18
    let v := digits c
    if coords (5-s) v == r % 9 then normals[s]![(r/9)%2]![coords s v]! else 0
  else
    let k := r / 6
    let s := triplePairs[J]![k]!
    let a := c / 9
    let b := c / 3 % 3
    let y := c % 3
    let other := if k == 0 then y else if k == 1 then b else a
    let j := if k == 0 then 3*a+b else if k == 1 then 3*a+y else 3*b+y
    if other == r % 3 then normals[s]![(r/3)%2]![j]! else 0

private def rowList : List (List Nat) := [
  [0,13,16,2,14,1,7,12,17,5,15,11,3,4,8,6,9,10],
  [0,6,7,5,4,9,10,3,11,13,14,15,12,17,2,8,16,1],
  [12,15,0,3,1,4,11,10,8,9,5,2,14,16,7,13,6,17],
  [10,11,12,15,4,3,9,0,6,1,8,5,13,16,7,14,2,17],
  [32,35,34,48,49,52,31,51,53,54,33,50,30,45,29,17,46,14,39,40,43,60,47,11,55,59,92,97,106,28,27,0,42,3,8,95,100,15,62,63,96,44,16,91,41,22,36,58,13,104,99,12,37,76,79,93,105,85,98,18,61,74,4,78,83,102,9,24,90,19,20,57,107,75,80,2,26,21,25,88]]
private def colList : List (List Nat) := [
  [21,11,14,23,25,19,22,2,26,17,8,5,18,20,13,0,15,6],
  [0,9,12,17,16,2,5,6,25,11,20,1,4,22,23,24,14,19],
  [7,6,3,0,4,1,8,5,15,2,14,23,20,25,12,16,9,24],
  [14,17,7,6,13,12,2,3,0,4,1,8,16,15,9,25,5,18],
  [44,53,25,11,14,23,43,20,79,21,24,70,42,2,35,80,5,41,36,39,48,75,61,38,19,50,22,65,68,34,33,9,45,12,71,47,10,78,77,18,56,52,16,13,69,37,54,46,40,49,1,66,30,57,67,29,62,72,74,0,73,26,59,27,17,28,63,3,55,32,64,60,76,4,58,8,51,31,6,7]]
private def shapeOK (j : Nat) : Bool :=
  let rs := rowList[j]!
  let cs := colList[j]!
  let n := if j == 4 then 80 else 18
  rs.length == n && cs.length == n &&
  rs.all (fun i => i < (if j == 4 then 108 else 18)) &&
  cs.all (fun i => i < (if j == 4 then 81 else 27)) &&
  rs.eraseDups.length == n && cs.eraseDups.length == n

private abbrev Row := List (Nat × Int)
private def initial (j : Nat) : List Row :=
  let colsWithPosition := colList[j]!.zipIdx
  rowList[j]!.map fun r => colsWithPosition.filterMap fun p =>
    let v := inc j r p.1
    if v == 0 then none else some (p.2,v)

private def insert (j : Nat) (a : Int) : Row → Row
  | [] => if a == 0 then [] else [(j,a)]
  | (k,b) :: xs =>
    if j < k then (j,a) :: (k,b) :: xs
    else if j == k then (if a+b == 0 then xs else (k,a+b) :: xs)
    else (k,b) :: insert j a xs

/-- Entries are stored in increasing column order.
Subtract the pivot-row multiple and discard the first column. -/
private def stepRow (i : Nat) (p : Int) (top : Row) (other : Row) : Row :=
  match other with
  | [] => []
  | (j,b) :: ys =>
    if j == i then top.foldl (fun r e => insert e.1 (-p*b*e.2) r) ys
    else other

private def run : Nat → Nat → List Row → Option Int
  | 0, _, [] => some 1
  | n+1, i, ((j,p) :: top) :: rest =>
    if j == i && p.natAbs == 1 then
      (run n (i+1) (rest.map (stepRow i p top))).map (fun z => p*z)
    else none
  | _, _, _ => none

theorem orderedMinors : (List.range 5).all shapeOK = true := by decide
theorem unitBCD : run 18 0 (initial 0) = some (-1) := by decide
theorem unitACD : run 18 0 (initial 1) = some (-1) := by decide
theorem unitABD : run 18 0 (initial 2) = some (-1) := by decide
theorem unitABC : run 18 0 (initial 3) = some 1 := by decide
theorem unitABCD : run 80 0 (initial 4) = some 1 := by decide

#print axioms orderedMinors
#print axioms unitBCD
#print axioms unitACD
#print axioms unitABD
#print axioms unitABC
#print axioms unitABCD

end SixPair
