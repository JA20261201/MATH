import Std

/-! Finite arithmetic for an explicit integral four-slot separator.
The two large determinants are checked via independent signed unit Schur
reductions, not the Python checker's fraction-free elimination. No native
decision procedure, external oracle, or Mathlib is used. See the supplement
for the determinant identity behind each step and its geometric application. -/
namespace Cycle20.FourSlot
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def tensor : List Int := [0,1,0,-1,1,0,1,-1,0,0,1,-1,1,0,0,-1,1,0,0,0,0,0,0,0,-1,1,0,-1,1,-1,-1,0,0,1,0,0,0,1,0,-1,1,0,1,-1,0,1,-1,0,-1,1,0,-1,0,1,1,0,0,1,-1,0,-1,1,0,1,-1,0,-1,1,0,-1,-1,1,1,-1,0,-1,1,0,-1,-1,1]
private def forms : List (List (List Int)) := [[[1,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,1,-1]],[[0,0,1,0,0,0,0,-1,0],[0,0,0,0,1,0,1,0,0]],[[0,1,-1,0,-1,1,1,2,1],[0,0,3,1,2,0,-1,-2,-2]],[[0,1,1,0,0,0,0,0,0],[0,0,0,0,0,0,1,1,0]],[[1,2,1,-1,0,2,4,4,4],[0,0,2,0,1,1,2,1,3]],[[-2,2,3,1,-1,0,0,0,6],[0,0,0,0,0,1,0,0,0]]]
private def digit (x pos : Nat) : Nat := x/(3^(3-pos))%3
private def rowPart (s x : Nat) : Nat :=
  let a := digit x 0; let b := digit x 1; let c := digit x 2; let d := digit x 3
  match s with
  | 0 => 3*a + b | 1 => 3*a+c | 2 => 3*a+d
  | 3 => 3*b+c | 4 => 3*b+d | _ => 3*c+d

private def flattenAt (s r c : Nat) : Int :=
  let a := r/3; let b := r%3; let u := c/3; let v := c%3
  let idx := match s with
    | 0 => 27*a+9*b+3*u+v | 1 => 27*a+9*u+3*b+v
    | 2 => 27*a+9*u+3*v+b | 3 => 27*u+9*a+3*b+v
    | 4 => 27*u+9*a+3*v+b | _ => 27*u+9*v+3*a+b
  tensor[idx]!

private def flat (s : Nat) : List (List Int) :=
  (List.range 9).map (fun i => (List.range 9).map (flattenAt s i))

private def chartsI : List (List Nat) := [[1,2,3,4,5,6,8],[0,1,3,5,6,7,8],[0,2,4,5,6,7,8],[0,2,3,4,5,7,8],[1,2,3,5,6,7,8],[0,1,2,4,6,7,8]]
private def chartsJ : List (List Nat) := [[0,1,2,4,6,7,8],[1,2,3,5,6,7,8],[0,2,3,4,5,7,8],[0,2,4,5,6,7,8],[0,1,3,5,6,7,8],[1,2,3,4,5,6,8]]
private def dot (x y : List Int) : Int := ((x.zip y).map (fun (a,b) => a*b)).sum
private def transpose9 (m : List (List Int)) : List (List Int) :=
  (List.range 9).map (fun j => m.map (fun r => r[j]!))

/-- Every listed pair covector annihilates all nine integer column vectors. -/
theorem actualAnnihilators :
  (List.range 6).all (fun s => forms[s]!.all (fun u =>
    (transpose9 (flat s)).all (fun c => dot u c == 0))) = true := by decide

private def dropAt {α : Type} (i : Nat) (xs : List α) := xs.take i ++ xs.drop (i+1)
private def squareDet : Nat → List (List Int) → Int
  | 0, _ => 1
  | n+1, xs =>
    let row := xs.head!
    ((List.range (n+1)).map (fun j =>
      if (row[j]! : Int) = (0:Int) then (0:Int) else
      (if j % 2 = 0 then row[j]! else -row[j]!) *
       squareDet n (xs.tail.map (dropAt j)))).sum
private def minor (m : List (List Int)) (rs cs : List Nat) : List (List Int) :=
  rs.map (fun i => cs.map fun j => m[i]![j]!)

/-- Determinants of the designated seven-by-seven charts, by sparse Laplace expansion. -/
theorem sixUnitCharts :
  (List.range 6).map (fun s => squareDet 7 (minor (flat s) chartsI[s]! chartsJ[s]!)) =
    [1,1,1,1,1,1] := by decide

theorem freeCoordinates :
  (List.range 6).all (fun s =>
    let frs := (List.range 9).filter fun i => !chartsI[s]!.contains i
    ((forms[s]!.map fun u => frs.map fun j => u[j]!) ==
      ([[1,0],[0,1]] : List (List Int)))) = true := by decide

/-- The integral Bezout endpoint: divisibility of both large minors by a
nonunit modulus contradicts their fixed combination at the target. -/
theorem unitIdentity : (1215:Int) + 19*(-64) = -1 := by decide


private abbrev Row := List (Nat × Int)
private abbrev Matrix := List (Nat × Row)
private def entry (r j : Nat) : Int :=
  let s := r / 18
  if rowPart (5-s) j = r%9 then forms[s]![(r/9)%2]![rowPart s j]!
  else 0
private def initM (rs cs : List Nat) : Matrix :=
  rs.map fun i => (i, cs.filterMap fun j =>
    let v := entry i j
    if v = 0 then none else some (j,v))
private def coeff (xs : Row) (j : Nat) : Int :=
  ((xs.find? (fun x => x.1 == j)).map Prod.snd).getD 0
private def insertCoeff (j : Nat) (v : Int) : Row → Row
  | [] => if v = 0 then [] else [(j,v)]
  | (k,w)::xs => if j < k then (j,v)::(k,w)::xs
    else if j = k then (if v+w = 0 then xs else (k,v+w)::xs)
    else (k,w)::insertCoeff j v xs
private def addScaled (u v : Row) (a : Int) : Row :=
  if a = 0 then u else v.foldl (fun acc e => insertCoeff e.1 (a*e.2) acc) u

/-- Unit pivots eliminate using integer-only operations. Index labels stay
fixed; remaining rows/columns preserve their original relative order. -/
private def runPlan : List (Nat × Nat) → Matrix → List Nat → Int →
    Option (Int × List (List Int))
  | [], m, cs, sign => some (sign, m.map (fun row => cs.map (coeff row.2)))
  | (i,j)::plan, m, cs, sign => do
    let pos := (m.map Prod.fst).idxOf i
    let posj := cs.idxOf j
    guard (pos < m.length && posj < cs.length)
    let pivotRow := m[pos]!.2
    let w := coeff pivotRow j
    guard (w == 1 || w == -1)
    let newMat := m.filterMap fun (h,row) =>
      if h = i then none else some (h, addScaled row pivotRow (-w*coeff row j))
    let newSign := (if (pos+posj)%2 = 0 then w else -w)*sign
    runPlan plan newMat (cs.erase j) newSign

private def rows2 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,61,63,64,65,66,67,68,72,73,75,76,81,90,91,92]
private def cols2 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75]
private def path2 : List (Nat × Nat) := [(13,67),(14,68),(15,69),(16,70),(17,71),(21,15),(22,16),(23,17),(24,24),(25,25),(26,26),(44,52),(53,51),(6,42),(8,44),(57,33),(59,35),(0,0),(1,37),(2,38),(7,43),(12,66),(18,6),(20,59),(27,54),(28,55),(29,56),(58,34),(61,61),(63,21),(66,45),(68,47),(3,3),(4,40),(5,41),(9,63),(10,64),(11,65),(50,57),(64,22),(65,23),(67,46),(19,58),(33,48),(35,50),(40,13),(41,7),(38,60),(47,62),(30,39),(31,73),(45,27),(36,28),(75,29),(46,30),(37,31),(76,32),(32,5),(55,8),(34,49),(54,72),(49,75),(56,4),(91,12),(48,36),(39,1),(72,9),(81,11),(42,19),(43,74)]
private def core2 : List (List Int) := [[0,0,6,0,3],[0,0,-3,0,-3],[-12,-3,-32,-22,-44],[9,6,-33,0,0],[0,0,9,-3,6]]
theorem signedCore2 : runPlan path2 (initM rows2 cols2) cols2 1 =
    some (1,core2) := by decide
theorem coreDet2 : (1:Int) * squareDet 5 core2 = 1215 := by decide

#print axioms signedCore2
#print axioms coreDet2
private def rows3 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,53,54,55,56,57,58,59,60,63,64,65,66,67,68,69,72,73,75,76,81,82,100,101]
private def cols3 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,39,40,41,42,43,44,45,46,47,48,49,50,51,52,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77]
private def path3 : List (Nat × Nat) := [(1,1),(2,2),(15,69),(16,70),(17,71),(21,15),(24,24),(53,51),(44,52),(25,25),(26,26),(72,9),(0,0),(73,12),(100,14),(101,23),(65,20),(3,3),(6,42),(8,44),(13,76),(14,77),(22,16),(57,33),(59,35),(63,18),(4,4),(7,43),(12,66),(18,6),(19,58),(20,59),(23,17),(27,54),(28,55),(29,56),(33,48),(58,34),(60,60),(64,19),(66,45),(68,47),(5,41),(9,63),(10,64),(11,65),(30,39),(34,49),(67,46),(69,75),(81,10),(82,13),(31,40),(35,50),(36,29),(45,27),(75,28),(48,36),(32,5),(54,57),(55,7),(56,8),(38,62),(37,31),(46,30),(76,32),(50,72),(41,67),(42,22),(43,74)]
private def core3 : List (List Int) := [[-2,2,0,3,11],[0,-2,0,0,-6],[0,0,2,0,2],[0,0,0,2,4],[0,0,0,-6,-8]]
theorem signedCore3 : runPlan path3 (initM rows3 cols3) cols3 1 =
    some (-1,core3) := by decide
theorem coreDet3 : (-1:Int) * squareDet 5 core3 = -64 := by decide

#print axioms signedCore3
#print axioms coreDet3

#print axioms actualAnnihilators
#print axioms sixUnitCharts
#print axioms freeCoordinates
#print axioms unitIdentity
end Cycle20.FourSlot
