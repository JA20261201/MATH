import Std
namespace OA9Third
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- Words use lexicographic base-three encoding. Pairs and domains are four-bit masks.
def dig (w i : Nat) := w / (3^(3-i)) % 3
def sel (P i : Nat) := (P / 2^i) % 2 == 1
def pd (x p : Nat) (i : Nat) : Nat := if sel p i then dig x i * 3^(3-i) else 0
def projectSpec (w P : Nat) : Nat := pd w P 0 + pd w P 1 + pd w P 2 + pd w P 3
def projectionTable : Array (Array Nat) := #[#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,27,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54,54],#[0,0,0,0,0,0,0,0,0,9,9,9,9,9,9,9,9,9,18,18,18,18,18,18,18,18,18,0,0,0,0,0,0,0,0,0,9,9,9,9,9,9,9,9,9,18,18,18,18,18,18,18,18,18,0,0,0,0,0,0,0,0,0,9,9,9,9,9,9,9,9,9,18,18,18,18,18,18,18,18,18],#[0,0,0,0,0,0,0,0,0,9,9,9,9,9,9,9,9,9,18,18,18,18,18,18,18,18,18,27,27,27,27,27,27,27,27,27,36,36,36,36,36,36,36,36,36,45,45,45,45,45,45,45,45,45,54,54,54,54,54,54,54,54,54,63,63,63,63,63,63,63,63,63,72,72,72,72,72,72,72,72,72],#[0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6],#[0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6,0,0,0,3,3,3,6,6,6,27,27,27,30,30,30,33,33,33,27,27,27,30,30,30,33,33,33,27,27,27,30,30,30,33,33,33,54,54,54,57,57,57,60,60,60,54,54,54,57,57,57,60,60,60,54,54,54,57,57,57,60,60,60],#[0,0,0,3,3,3,6,6,6,9,9,9,12,12,12,15,15,15,18,18,18,21,21,21,24,24,24,0,0,0,3,3,3,6,6,6,9,9,9,12,12,12,15,15,15,18,18,18,21,21,21,24,24,24,0,0,0,3,3,3,6,6,6,9,9,9,12,12,12,15,15,15,18,18,18,21,21,21,24,24,24],#[0,0,0,3,3,3,6,6,6,9,9,9,12,12,12,15,15,15,18,18,18,21,21,21,24,24,24,27,27,27,30,30,30,33,33,33,36,36,36,39,39,39,42,42,42,45,45,45,48,48,48,51,51,51,54,54,54,57,57,57,60,60,60,63,63,63,66,66,66,69,69,69,72,72,72,75,75,75,78,78,78],#[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2],#[0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,0,1,2,27,28,29,27,28,29,27,28,29,27,28,29,27,28,29,27,28,29,27,28,29,27,28,29,27,28,29,54,55,56,54,55,56,54,55,56,54,55,56,54,55,56,54,55,56,54,55,56,54,55,56,54,55,56],#[0,1,2,0,1,2,0,1,2,9,10,11,9,10,11,9,10,11,18,19,20,18,19,20,18,19,20,0,1,2,0,1,2,0,1,2,9,10,11,9,10,11,9,10,11,18,19,20,18,19,20,18,19,20,0,1,2,0,1,2,0,1,2,9,10,11,9,10,11,9,10,11,18,19,20,18,19,20,18,19,20],#[0,1,2,0,1,2,0,1,2,9,10,11,9,10,11,9,10,11,18,19,20,18,19,20,18,19,20,27,28,29,27,28,29,27,28,29,36,37,38,36,37,38,36,37,38,45,46,47,45,46,47,45,46,47,54,55,56,54,55,56,54,55,56,63,64,65,63,64,65,63,64,65,72,73,74,72,73,74,72,73,74],#[0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8],#[0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8,0,1,2,3,4,5,6,7,8,27,28,29,30,31,32,33,34,35,27,28,29,30,31,32,33,34,35,27,28,29,30,31,32,33,34,35,54,55,56,57,58,59,60,61,62,54,55,56,57,58,59,60,61,62,54,55,56,57,58,59,60,61,62],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26],#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80]]
def project (w P : Nat) := projectionTable[P]![w]!
private theorem projection0 : (List.range 81).all (fun w => project w 0 == projectSpec w 0) = true := by decide
private theorem projection1 : (List.range 81).all (fun w => project w 1 == projectSpec w 1) = true := by decide
private theorem projection2 : (List.range 81).all (fun w => project w 2 == projectSpec w 2) = true := by decide
private theorem projection3 : (List.range 81).all (fun w => project w 3 == projectSpec w 3) = true := by decide
private theorem projection4 : (List.range 81).all (fun w => project w 4 == projectSpec w 4) = true := by decide
private theorem projection5 : (List.range 81).all (fun w => project w 5 == projectSpec w 5) = true := by decide
private theorem projection6 : (List.range 81).all (fun w => project w 6 == projectSpec w 6) = true := by decide
private theorem projection7 : (List.range 81).all (fun w => project w 7 == projectSpec w 7) = true := by decide
private theorem projection8 : (List.range 81).all (fun w => project w 8 == projectSpec w 8) = true := by decide
private theorem projection9 : (List.range 81).all (fun w => project w 9 == projectSpec w 9) = true := by decide
private theorem projection10 : (List.range 81).all (fun w => project w 10 == projectSpec w 10) = true := by decide
private theorem projection11 : (List.range 81).all (fun w => project w 11 == projectSpec w 11) = true := by decide
private theorem projection12 : (List.range 81).all (fun w => project w 12 == projectSpec w 12) = true := by decide
private theorem projection13 : (List.range 81).all (fun w => project w 13 == projectSpec w 13) = true := by decide
private theorem projection14 : (List.range 81).all (fun w => project w 14 == projectSpec w 14) = true := by decide
private theorem projection15 : (List.range 81).all (fun w => project w 15 == projectSpec w 15) = true := by decide
theorem project_exact (P w : Nat) (hP : P < 16) (hw : w < 81) : project w P = projectSpec w P := by
  have rows : ∀ i < 16, (List.range 81).all (fun v => project v i == projectSpec v i) = true
    | 0, _ => projection0
    | 1, _ => projection1
    | 2, _ => projection2
    | 3, _ => projection3
    | 4, _ => projection4
    | 5, _ => projection5
    | 6, _ => projection6
    | 7, _ => projection7
    | 8, _ => projection8
    | 9, _ => projection9
    | 10, _ => projection10
    | 11, _ => projection11
    | 12, _ => projection12
    | 13, _ => projection13
    | 14, _ => projection14
    | 15, _ => projection15
    | i+16, h => by omega
  exact beq_iff_eq.mp (List.all_eq_true.mp (rows P hP) w (List.mem_range.mpr hw))
def blend (w v P : Nat) := project w P + project v (15-P)
def codeword (s t : Nat) := 27*s + 9*t + 3*((s+t)%3) + (2*s+t)%3
def code := (List.range 9).map fun i => codeword (i/3) (i%3)
def pairs : List Nat := [3,5,9,6,10,12]
def cuts : List Nat := [3,5,9]
def lookupSpec (P w : Nat) := (code.find? fun v => projectSpec v P == projectSpec w P).getD 81
def tab3 : Array Nat := #[0,0,0,0,0,0,0,0,0,13,13,13,13,13,13,13,13,13,26,26,26,26,26,26,26,26,26,32,32,32,32,32,32,32,32,32,42,42,42,42,42,42,42,42,42,46,46,46,46,46,46,46,46,46,61,61,61,61,61,61,61,61,61,65,65,65,65,65,65,65,65,65,75,75,75,75,75,75,75,75,75]
def tab5 : Array Nat := #[0,0,0,13,13,13,26,26,26,0,0,0,13,13,13,26,26,26,0,0,0,13,13,13,26,26,26,46,46,46,32,32,32,42,42,42,46,46,46,32,32,32,42,42,42,46,46,46,32,32,32,42,42,42,65,65,65,75,75,75,61,61,61,65,65,65,75,75,75,61,61,61,65,65,65,75,75,75,61,61,61]
def tab9 : Array Nat := #[0,13,26,0,13,26,0,13,26,0,13,26,0,13,26,0,13,26,0,13,26,0,13,26,0,13,26,42,46,32,42,46,32,42,46,32,42,46,32,42,46,32,42,46,32,42,46,32,42,46,32,42,46,32,75,61,65,75,61,65,75,61,65,75,61,65,75,61,65,75,61,65,75,61,65,75,61,65,75,61,65]
def tab6 : Array Nat := #[0,0,0,32,32,32,61,61,61,65,65,65,13,13,13,42,42,42,46,46,46,75,75,75,26,26,26,0,0,0,32,32,32,61,61,61,65,65,65,13,13,13,42,42,42,46,46,46,75,75,75,26,26,26,0,0,0,32,32,32,61,61,61,65,65,65,13,13,13,42,42,42,46,46,46,75,75,75,26,26,26]
def tab10 : Array Nat := #[0,61,32,0,61,32,0,61,32,42,13,65,42,13,65,42,13,65,75,46,26,75,46,26,75,46,26,0,61,32,0,61,32,0,61,32,42,13,65,42,13,65,42,13,65,75,46,26,75,46,26,75,46,26,0,61,32,0,61,32,0,61,32,42,13,65,42,13,65,42,13,65,75,46,26,75,46,26,75,46,26]
def tab12 : Array Nat := #[0,46,65,75,13,32,42,61,26,0,46,65,75,13,32,42,61,26,0,46,65,75,13,32,42,61,26,0,46,65,75,13,32,42,61,26,0,46,65,75,13,32,42,61,26,0,46,65,75,13,32,42,61,26,0,46,65,75,13,32,42,61,26,0,46,65,75,13,32,42,61,26,0,46,65,75,13,32,42,61,26]
def cw (P w : Nat) : Nat := match P with
  | 3 => tab3[w]!
  | 5 => tab5[w]!
  | 9 => tab9[w]!
  | 6 => tab6[w]!
  | 10 => tab10[w]!
  | 12 => tab12[w]!
  | _ => 81

def labels (x P : Nat) : List Nat := [cw P x, cw (15-P) x]
-- A valid edge is two ordered cells having all four endpoint labels distinct on each cut.
def edge (x y : Nat) : Bool := x < y && cuts.all fun P =>
  ((labels x P ++ labels y P).eraseDups.length == 4)
def edgeSpec (x y : Nat) : Bool := x < y && cuts.all fun P =>
  ([lookupSpec P x, lookupSpec (15-P) x, lookupSpec P y, lookupSpec (15-P) y].eraseDups.length == 4)
theorem checkLookup3 : (List.range 81).all (fun w => cw 3 w == lookupSpec 3 w) = true := by decide
theorem checkLookup5 : (List.range 81).all (fun w => cw 5 w == lookupSpec 5 w) = true := by decide
theorem checkLookup9 : (List.range 81).all (fun w => cw 9 w == lookupSpec 9 w) = true := by decide
theorem checkLookup6 : (List.range 81).all (fun w => cw 6 w == lookupSpec 6 w) = true := by decide
theorem checkLookup10 : (List.range 81).all (fun w => cw 10 w == lookupSpec 10 w) = true := by decide
theorem checkLookup12 : (List.range 81).all (fun w => cw 12 w == lookupSpec 12 w) = true := by decide
theorem lookup_exact (P w : Nat) (hp : P ∈ pairs) (hw : w < 81) :
    cw P w = lookupSpec P w := by
  have hh : (List.range 81).all (fun v => cw P v == lookupSpec P v) = true := by
    simp [pairs] at hp
    rcases hp with h|h|h|h|h|h <;> subst P
    · exact checkLookup3
    · exact checkLookup5
    · exact checkLookup9
    · exact checkLookup6
    · exact checkLookup10
    · exact checkLookup12
  exact beq_iff_eq.mp (List.all_eq_true.mp hh w (List.mem_range.mpr hw))
theorem edge_exact (a b : Nat) (ha : a < 81) (hb : b < 81) :
    edge a b = edgeSpec a b := by
  simp [edge, edgeSpec, cuts, labels, lookup_exact 3 a (by decide) ha, lookup_exact 3 b (by decide) hb, lookup_exact 5 a (by decide) ha, lookup_exact 5 b (by decide) hb, lookup_exact 9 a (by decide) ha, lookup_exact 9 b (by decide) hb, lookup_exact 6 a (by decide) ha, lookup_exact 6 b (by decide) hb, lookup_exact 10 a (by decide) ha, lookup_exact 10 b (by decide) hb, lookup_exact 12 a (by decide) ha, lookup_exact 12 b (by decide) hb]
def neighbors : Array (List Nat) := #[[],[17,23,35,38,43,44,59,74,76,77],[16,22,34,37,43,44,58,73,76,77],[17,25,34,49,51,52,62,68,69,71],[20,24,33,48,51,52,56,73,74,77],[15,19,55,60,66,69,71,73,74,76],[14,22,31,48,49,52,59,66,68,71],[11,21,29,30,37,38,44,48,49,51],[10,12,28,37,38,43,57,66,68,69],[23,25,41,47,48,50,70,73,78,79],[24,29,34,35,44,69,72,78,79],[21,28,34,35,39,43,45,48,50],[20,38,45,47,50,59,60,62,71],[],[18,36,45,47,48,57,60,62,69],[19,57,59,62,64,68,72,73,79],[18,28,29,35,38,63,72,73,78],[28,29,34,37,57,59,60,66],[38,39,41,50,64,69,70,79],[56,58,59,63,69,70,77,78],[36,39,41,48,55,58,59,76],[31,33,34,36,38,41,47,52],[30,33,34,51,55,56,59,74],[36,38,39,45,55,56,58,73],[30,31,34,49,63,64,70,73],[30,31,33,48,63,64,69,72],[],[40,53,58,62,64,66,67,74,78,80],[39,44,57,63,66,67],[43,51,60,72,78,80],[37,52,55,63,64,67],[36,51,54,63,64,66],[],[47,49,56,72,74,80],[38,48],[37,45,54,72,74,78],[50,55,57,58,67],[54,57,58,66],[48],[47,54,55,58,64],[53,54,55,57,63,71,77,79,80],[45,52,70,76,79,80],[],[50,68,76,77,80],[49,67,76,77,79],[56,60,62,80],[],[54,60,62,78],[],[68,70,71,80],[67,70,71,79],[54,56,62,74],[67,68,71,77],[54,56,60,67,68,70,72,76],[67,80],[66,77],[76,78],[64,71],[63,74],[69,73],[68,74],[],[66,72],[79],[78],[],[],[80],[79],[73],[72,77],[76],[],[],[],[],[],[],[],[],[]]
def nb (a : Nat) := neighbors[a]!
def neighborRow (a : Nat) := (List.range 81).filter (edge a)
private theorem row0 : nb 0 = neighborRow 0 := by decide
private theorem row1 : nb 1 = neighborRow 1 := by decide
private theorem row2 : nb 2 = neighborRow 2 := by decide
private theorem row3 : nb 3 = neighborRow 3 := by decide
private theorem row4 : nb 4 = neighborRow 4 := by decide
private theorem row5 : nb 5 = neighborRow 5 := by decide
private theorem row6 : nb 6 = neighborRow 6 := by decide
private theorem row7 : nb 7 = neighborRow 7 := by decide
private theorem row8 : nb 8 = neighborRow 8 := by decide
private theorem row9 : nb 9 = neighborRow 9 := by decide
private theorem row10 : nb 10 = neighborRow 10 := by decide
private theorem row11 : nb 11 = neighborRow 11 := by decide
private theorem row12 : nb 12 = neighborRow 12 := by decide
private theorem row13 : nb 13 = neighborRow 13 := by decide
private theorem row14 : nb 14 = neighborRow 14 := by decide
private theorem row15 : nb 15 = neighborRow 15 := by decide
private theorem row16 : nb 16 = neighborRow 16 := by decide
private theorem row17 : nb 17 = neighborRow 17 := by decide
private theorem row18 : nb 18 = neighborRow 18 := by decide
private theorem row19 : nb 19 = neighborRow 19 := by decide
private theorem row20 : nb 20 = neighborRow 20 := by decide
private theorem row21 : nb 21 = neighborRow 21 := by decide
private theorem row22 : nb 22 = neighborRow 22 := by decide
private theorem row23 : nb 23 = neighborRow 23 := by decide
private theorem row24 : nb 24 = neighborRow 24 := by decide
private theorem row25 : nb 25 = neighborRow 25 := by decide
private theorem row26 : nb 26 = neighborRow 26 := by decide
private theorem row27 : nb 27 = neighborRow 27 := by decide
private theorem row28 : nb 28 = neighborRow 28 := by decide
private theorem row29 : nb 29 = neighborRow 29 := by decide
private theorem row30 : nb 30 = neighborRow 30 := by decide
private theorem row31 : nb 31 = neighborRow 31 := by decide
private theorem row32 : nb 32 = neighborRow 32 := by decide
private theorem row33 : nb 33 = neighborRow 33 := by decide
private theorem row34 : nb 34 = neighborRow 34 := by decide
private theorem row35 : nb 35 = neighborRow 35 := by decide
private theorem row36 : nb 36 = neighborRow 36 := by decide
private theorem row37 : nb 37 = neighborRow 37 := by decide
private theorem row38 : nb 38 = neighborRow 38 := by decide
private theorem row39 : nb 39 = neighborRow 39 := by decide
private theorem row40 : nb 40 = neighborRow 40 := by decide
private theorem row41 : nb 41 = neighborRow 41 := by decide
private theorem row42 : nb 42 = neighborRow 42 := by decide
private theorem row43 : nb 43 = neighborRow 43 := by decide
private theorem row44 : nb 44 = neighborRow 44 := by decide
private theorem row45 : nb 45 = neighborRow 45 := by decide
private theorem row46 : nb 46 = neighborRow 46 := by decide
private theorem row47 : nb 47 = neighborRow 47 := by decide
private theorem row48 : nb 48 = neighborRow 48 := by decide
private theorem row49 : nb 49 = neighborRow 49 := by decide
private theorem row50 : nb 50 = neighborRow 50 := by decide
private theorem row51 : nb 51 = neighborRow 51 := by decide
private theorem row52 : nb 52 = neighborRow 52 := by decide
private theorem row53 : nb 53 = neighborRow 53 := by decide
private theorem row54 : nb 54 = neighborRow 54 := by decide
private theorem row55 : nb 55 = neighborRow 55 := by decide
private theorem row56 : nb 56 = neighborRow 56 := by decide
private theorem row57 : nb 57 = neighborRow 57 := by decide
private theorem row58 : nb 58 = neighborRow 58 := by decide
private theorem row59 : nb 59 = neighborRow 59 := by decide
private theorem row60 : nb 60 = neighborRow 60 := by decide
private theorem row61 : nb 61 = neighborRow 61 := by decide
private theorem row62 : nb 62 = neighborRow 62 := by decide
private theorem row63 : nb 63 = neighborRow 63 := by decide
private theorem row64 : nb 64 = neighborRow 64 := by decide
private theorem row65 : nb 65 = neighborRow 65 := by decide
private theorem row66 : nb 66 = neighborRow 66 := by decide
private theorem row67 : nb 67 = neighborRow 67 := by decide
private theorem row68 : nb 68 = neighborRow 68 := by decide
private theorem row69 : nb 69 = neighborRow 69 := by decide
private theorem row70 : nb 70 = neighborRow 70 := by decide
private theorem row71 : nb 71 = neighborRow 71 := by decide
private theorem row72 : nb 72 = neighborRow 72 := by decide
private theorem row73 : nb 73 = neighborRow 73 := by decide
private theorem row74 : nb 74 = neighborRow 74 := by decide
private theorem row75 : nb 75 = neighborRow 75 := by decide
private theorem row76 : nb 76 = neighborRow 76 := by decide
private theorem row77 : nb 77 = neighborRow 77 := by decide
private theorem row78 : nb 78 = neighborRow 78 := by decide
private theorem row79 : nb 79 = neighborRow 79 := by decide
private theorem row80 : nb 80 = neighborRow 80 := by decide
theorem neighbors_exact : ∀ i < 81, nb i = neighborRow i
  | 0, _ => row0
  | 1, _ => row1
  | 2, _ => row2
  | 3, _ => row3
  | 4, _ => row4
  | 5, _ => row5
  | 6, _ => row6
  | 7, _ => row7
  | 8, _ => row8
  | 9, _ => row9
  | 10, _ => row10
  | 11, _ => row11
  | 12, _ => row12
  | 13, _ => row13
  | 14, _ => row14
  | 15, _ => row15
  | 16, _ => row16
  | 17, _ => row17
  | 18, _ => row18
  | 19, _ => row19
  | 20, _ => row20
  | 21, _ => row21
  | 22, _ => row22
  | 23, _ => row23
  | 24, _ => row24
  | 25, _ => row25
  | 26, _ => row26
  | 27, _ => row27
  | 28, _ => row28
  | 29, _ => row29
  | 30, _ => row30
  | 31, _ => row31
  | 32, _ => row32
  | 33, _ => row33
  | 34, _ => row34
  | 35, _ => row35
  | 36, _ => row36
  | 37, _ => row37
  | 38, _ => row38
  | 39, _ => row39
  | 40, _ => row40
  | 41, _ => row41
  | 42, _ => row42
  | 43, _ => row43
  | 44, _ => row44
  | 45, _ => row45
  | 46, _ => row46
  | 47, _ => row47
  | 48, _ => row48
  | 49, _ => row49
  | 50, _ => row50
  | 51, _ => row51
  | 52, _ => row52
  | 53, _ => row53
  | 54, _ => row54
  | 55, _ => row55
  | 56, _ => row56
  | 57, _ => row57
  | 58, _ => row58
  | 59, _ => row59
  | 60, _ => row60
  | 61, _ => row61
  | 62, _ => row62
  | 63, _ => row63
  | 64, _ => row64
  | 65, _ => row65
  | 66, _ => row66
  | 67, _ => row67
  | 68, _ => row68
  | 69, _ => row69
  | 70, _ => row70
  | 71, _ => row71
  | 72, _ => row72
  | 73, _ => row73
  | 74, _ => row74
  | 75, _ => row75
  | 76, _ => row76
  | 77, _ => row77
  | 78, _ => row78
  | 79, _ => row79
  | 80, _ => row80
  | i+81, h => by omega


def triples (a : Nat) : List (Nat × Nat) :=
 (nb a).flatMap fun b => ((nb b).filter fun c => (nb a).contains c).map fun c => (b,c)
theorem mem_triples (a b c : Nat) (ha : a < 81) (hb : b < 81) (hc : c < 81)
    (hab : edge a b = true) (hbc : edge b c = true) (hac : edge a c = true) :
    (b,c) ∈ triples a := by
  have hn (i j : Nat) (hi : i < 81) (hj : j < 81) (h : edge i j = true) : j ∈ nb i := by
    rw [neighbors_exact i hi]; exact List.mem_filter.mpr ⟨List.mem_range.mpr hj,h⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,hn a b ha hb hab,List.mem_map.mpr ⟨c,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨hn b c hb hc hbc, by simpa using hn a c ha hc hac⟩
structure Witness where
  dom : Nat
  z : Nat
  w : Nat
  P : Nat
  H : Nat
deriving Inhabited, Repr
def wit (a b c : Nat) : Witness := match a*6561+b*81+c with
  | 7997 => ⟨15,1,13,6,12⟩
  | 8462 => ⟨15,1,13,6,10⟩
  | 9470 => ⟨15,1,46,3,9⟩
  | 10120 => ⟨7,0,12,6,3⟩
  | 10121 => ⟨15,1,13,6,5⟩
  | 10201 => ⟨15,1,13,6,3⟩
  | 10202 => ⟨15,43,25,3,5⟩
  | 14491 => ⟨15,1,3,12,5⟩
  | 14938 => ⟨15,1,9,10,3⟩
  | 16177 => ⟨15,1,6,12,9⟩
  | 16681 => ⟨15,43,13,5,3⟩
  | 16682 => ⟨15,1,25,6,5⟩
  | 16762 => ⟨15,1,25,6,3⟩
  | 16763 => ⟨7,0,24,6,3⟩
  | 21094 => ⟨15,3,13,10,12⟩
  | 21777 => ⟨15,3,13,10,6⟩
  | 23720 => ⟨11,0,10,10,3⟩
  | 23723 => ⟨15,3,13,10,3⟩
  | 23876 => ⟨15,3,32,9,5⟩
  | 23963 => ⟨15,3,13,10,9⟩
  | 23966 => ⟨15,49,23,9,3⟩
  | 27912 => ⟨15,4,0,12,10⟩
  | 28261 => ⟨15,4,0,12,6⟩
  | 28973 => ⟨13,4,0,12,5⟩
  | 28991 => ⟨15,4,0,12,5⟩
  | 30431 => ⟨15,4,0,12,9⟩
  | 30449 => ⟨15,33,8,9,5⟩
  | 30533 => ⟨15,4,32,9,3⟩
  | 34039 => ⟨14,5,0,12,6⟩
  | 34093 => ⟨15,5,0,12,6⟩
  | 34413 => ⟨15,5,0,12,10⟩
  | 37326 => ⟨15,5,0,12,9⟩
  | 37739 => ⟨15,5,0,12,5⟩
  | 38467 => ⟨15,15,7,10,6⟩
  | 38632 => ⟨15,5,13,10,3⟩
  | 40548 => ⟨15,3,1,12,5⟩
  | 41207 => ⟨15,3,9,6,3⟩
  | 41943 => ⟨15,3,2,12,5⟩
  | 43403 => ⟨15,49,13,3,9⟩
  | 43406 => ⟨15,3,23,10,3⟩
  | 43646 => ⟨15,3,23,10,9⟩
  | 43649 => ⟨11,0,20,10,3⟩
  | 46839 => ⟨14,7,0,12,6⟩
  | 46866 => ⟨15,7,0,12,10⟩
  | 47666 => ⟨15,7,0,12,6⟩
  | 48327 => ⟨15,7,0,12,9⟩
  | 48394 => ⟨15,7,0,12,5⟩
  | 49053 => ⟨15,11,5,6,10⟩
  | 49540 => ⟨15,7,13,6,3⟩
  | 53367 => ⟨15,8,0,12,10⟩
  | 53498 => ⟨15,8,0,12,6⟩
  | 54813 => ⟨13,8,0,12,5⟩
  | 54822 => ⟨15,8,0,12,9⟩
  | 55542 => ⟨15,8,0,12,5⟩
  | 55551 => ⟨15,28,4,5,9⟩
  | 56039 => ⟨15,8,32,5,3⟩
  | 60985 => ⟨15,9,13,12,10⟩
  | 61122 => ⟨15,9,13,12,6⟩
  | 62440 => ⟨13,0,4,12,5⟩
  | 62449 => ⟨15,9,13,12,9⟩
  | 62934 => ⟨15,9,42,5,3⟩
  | 63169 => ⟨15,9,13,12,5⟩
  | 63178 => ⟨15,41,17,5,9⟩
  | 67588 => ⟨15,7,5,12,5⟩
  | 68031 => ⟨11,10,0,10,3⟩
  | 68037 => ⟨15,10,0,10,9⟩
  | 68517 => ⟨15,10,0,10,3⟩
  | 68523 => ⟨15,29,20,3,9⟩
  | 69253 => ⟨15,10,46,3,5⟩
  | 73906 => ⟨15,11,0,10,6⟩
  | 74478 => ⟨15,11,0,10,9⟩
  | 74973 => ⟨15,7,5,12,10⟩
  | 75051 => ⟨15,11,0,10,3⟩
  | 75704 => ⟨15,11,13,12,5⟩
  | 80411 => ⟨15,5,7,12,5⟩
  | 82437 => ⟨7,12,0,6,3⟩
  | 82439 => ⟨15,12,0,6,3⟩
  | 82599 => ⟨15,12,0,6,5⟩
  | 82601 => ⟨15,45,24,5,3⟩
  | 82853 => ⟨15,12,42,5,9⟩
  | 93381 => ⟨15,9,1,10,3⟩
  | 94827 => ⟨15,12,16,12,9⟩
  | 95559 => ⟨15,45,0,3,5⟩
  | 95561 => ⟨15,12,24,6,3⟩
  | 95721 => ⟨15,12,24,6,5⟩
  | 95723 => ⟨7,12,24,6,3⟩
  | 100013 => ⟨15,15,0,6,10⟩
  | 103096 => ⟨15,15,0,6,5⟩
  | 103267 => ⟨15,5,7,12,6⟩
  | 103509 => ⟨15,15,0,6,3⟩
  | 104002 => ⟨15,15,13,12,9⟩
  | 106472 => ⟨15,9,3,6,3⟩
  | 107307 => ⟨15,10,14,12,5⟩
  | 107397 => ⟨15,29,0,9,3⟩
  | 107403 => ⟨15,10,20,10,9⟩
  | 107883 => ⟨15,10,20,10,3⟩
  | 107889 => ⟨11,10,20,10,3⟩
  | 113862 => ⟨15,28,0,9,5⟩
  | 113871 => ⟨15,8,4,12,9⟩
  | 113946 => ⟨15,8,4,12,6⟩
  | 114591 => ⟨15,8,4,12,5⟩
  | 114600 => ⟨13,8,4,12,5⟩
  | 121321 => ⟨15,9,2,10,3⟩
  | 121489 => ⟨15,41,13,9,5⟩
  | 121498 => ⟨15,9,17,12,9⟩
  | 122218 => ⟨15,9,17,12,5⟩
  | 122227 => ⟨13,0,8,12,5⟩
  | 129273 => ⟨15,19,0,10,9⟩
  | 129420 => ⟨15,19,0,10,3⟩
  | 129507 => ⟨15,5,7,12,10⟩
  | 130406 => ⟨15,19,13,6,5⟩
  | 134191 => ⟨11,20,0,10,3⟩
  | 134194 => ⟨15,20,0,10,3⟩
  | 134434 => ⟨15,20,0,10,9⟩
  | 134437 => ⟨15,36,10,9,3⟩
  | 134617 => ⟨15,20,46,9,5⟩
  | 140328 => ⟨15,21,0,6,3⟩
  | 140501 => ⟨15,21,0,6,5⟩
  | 140573 => ⟨15,7,5,12,6⟩
  | 141154 => ⟨15,21,13,10,9⟩
  | 146827 => ⟨15,4,8,12,6⟩
  | 147071 => ⟨15,33,0,5,9⟩
  | 147089 => ⟨15,4,8,12,5⟩
  | 148529 => ⟨15,4,8,12,9⟩
  | 148547 => ⟨13,4,8,12,5⟩
  | 153874 => ⟨15,36,0,3,9⟩
  | 153877 => ⟨15,20,10,10,3⟩
  | 154117 => ⟨15,20,10,10,9⟩
  | 154120 => ⟨11,20,10,10,3⟩
  | 154604 => ⟨15,20,10,10,6⟩
  | 159957 => ⟨7,24,0,6,3⟩
  | 159958 => ⟨15,24,0,6,5⟩
  | 160038 => ⟨15,24,0,6,3⟩
  | 160039 => ⟨15,30,12,3,5⟩
  | 161503 => ⟨15,24,42,3,9⟩
  | 166518 => ⟨15,30,0,5,3⟩
  | 166519 => ⟨15,24,12,6,5⟩
  | 166599 => ⟨15,24,12,6,3⟩
  | 166600 => ⟨7,24,12,6,3⟩
  | 166770 => ⟨15,24,12,6,10⟩
  | 180440 => ⟨14,0,5,12,6⟩
  | 180467 => ⟨15,27,32,12,10⟩
  | 181507 => ⟨15,27,32,12,6⟩
  | 181919 => ⟨15,27,32,12,9⟩
  | 182235 => ⟨15,27,32,12,5⟩
  | 182409 => ⟨15,27,42,6,3⟩
  | 182654 => ⟨15,40,34,6,10⟩
  | 187339 => ⟨15,28,32,12,6⟩
  | 193832 => ⟨15,29,46,10,6⟩
  | 201109 => ⟨15,30,42,6,10⟩
  | 207576 => ⟨15,27,2,9,3⟩
  | 220562 => ⟨15,33,32,12,10⟩
  | 226200 => ⟨14,7,5,12,6⟩
  | 232686 => ⟨15,27,3,5,3⟩
  | 240313 => ⟨15,36,46,10,12⟩
  | 259740 => ⟨15,27,1,9,3⟩
  | 266787 => ⟨15,40,32,10,6⟩
  | 266894 => ⟨15,27,34,12,10⟩
  | 266972 => ⟨15,40,32,10,3⟩
  | 267128 => ⟨15,40,32,10,9⟩
  | 267622 => ⟨15,40,42,12,5⟩
  | 272726 => ⟨15,41,42,12,6⟩
  | 352174 => ⟨15,27,34,12,6⟩
  | 352345 => ⟨15,53,32,6,5⟩
  | 352661 => ⟨15,53,32,6,3⟩
  | 353475 => ⟨15,53,42,10,9⟩
  | 359801 => ⟨14,0,7,12,6⟩
  | 392761 => ⟨14,5,7,12,6⟩
  | _ => default

def subset (P D : Nat) := (P &&& D) == P
def forbiddenWith (lookup : Nat → Nat → Nat) (R : List Nat) (P w : Nat) := R.any fun r =>
  project w P == project (lookup (15-P) r) P
def safeWith (lookup : Nat → Nat → Nat) (R : List Nat) (D w : Nat) := project w D == w &&
  pairs.all fun P => !subset P D || !forbiddenWith lookup R P w
def isReverseWith (lookup : Nat → Nat → Nat) (R : List Nat) (u : Nat) := cuts.any fun P =>
 R.any fun r => blend (lookup (15-P) r) (lookup P r) P == u
def certWith (lookup : Nat → Nat → Nat) (a b c : Nat) (t : Witness) : Bool :=
 let R := [a,b,c]
 [7,11,13,14,15].contains t.dom && t.z < 81 && t.w < 81 &&
 project t.w t.dom == t.w && safeWith lookup R t.dom t.z &&
 pairs.contains t.P && pairs.contains t.H && subset t.P t.dom && subset t.H t.dom &&
 forbiddenWith lookup R t.P t.w && forbiddenWith lookup R t.H t.w &&
 project t.z (t.dom-t.P) == project t.w (t.dom-t.P) &&
 project t.z (t.dom-t.H) != project t.w (t.dom-t.H) &&
 isReverseWith lookup R (blend t.w (lookup t.P t.z) t.P) &&
 ((List.range 81).filter (safeWith lookup R t.dom)).length == 6

def boundedFast (P w : Nat) := if P ∈ pairs ∧ w < 81 then cw P w else 81
def boundedSpec (P w : Nat) := if P ∈ pairs ∧ w < 81 then lookupSpec P w else 81
theorem lookupFunctions : boundedFast = boundedSpec := by
  funext P w
  by_cases h : P ∈ pairs ∧ w < 81
  · simp [boundedFast, boundedSpec, h, lookup_exact P w h.1 h.2]
  · simp [boundedFast, boundedSpec, h]
def cert := certWith boundedFast
def certSpec := certWith boundedSpec
def certifiedRow (a : Nat) := (triples a).all fun bc => cert a bc.1 bc.2 (wit a bc.1 bc.2)
private theorem cert0 : certifiedRow 0 = true := by decide
private theorem cert1 : certifiedRow 1 = true := by decide
private theorem cert2 : certifiedRow 2 = true := by decide
private theorem cert3 : certifiedRow 3 = true := by decide
private theorem cert4 : certifiedRow 4 = true := by decide
private theorem cert5 : certifiedRow 5 = true := by decide
private theorem cert6 : certifiedRow 6 = true := by decide
private theorem cert7 : certifiedRow 7 = true := by decide
private theorem cert8 : certifiedRow 8 = true := by decide
private theorem cert9 : certifiedRow 9 = true := by decide
private theorem cert10 : certifiedRow 10 = true := by decide
private theorem cert11 : certifiedRow 11 = true := by decide
private theorem cert12 : certifiedRow 12 = true := by decide
private theorem cert13 : certifiedRow 13 = true := by decide
private theorem cert14 : certifiedRow 14 = true := by decide
private theorem cert15 : certifiedRow 15 = true := by decide
private theorem cert16 : certifiedRow 16 = true := by decide
private theorem cert17 : certifiedRow 17 = true := by decide
private theorem cert18 : certifiedRow 18 = true := by decide
private theorem cert19 : certifiedRow 19 = true := by decide
private theorem cert20 : certifiedRow 20 = true := by decide
private theorem cert21 : certifiedRow 21 = true := by decide
private theorem cert22 : certifiedRow 22 = true := by decide
private theorem cert23 : certifiedRow 23 = true := by decide
private theorem cert24 : certifiedRow 24 = true := by decide
private theorem cert25 : certifiedRow 25 = true := by decide
private theorem cert26 : certifiedRow 26 = true := by decide
private theorem cert27 : certifiedRow 27 = true := by decide
private theorem cert28 : certifiedRow 28 = true := by decide
private theorem cert29 : certifiedRow 29 = true := by decide
private theorem cert30 : certifiedRow 30 = true := by decide
private theorem cert31 : certifiedRow 31 = true := by decide
private theorem cert32 : certifiedRow 32 = true := by decide
private theorem cert33 : certifiedRow 33 = true := by decide
private theorem cert34 : certifiedRow 34 = true := by decide
private theorem cert35 : certifiedRow 35 = true := by decide
private theorem cert36 : certifiedRow 36 = true := by decide
private theorem cert37 : certifiedRow 37 = true := by decide
private theorem cert38 : certifiedRow 38 = true := by decide
private theorem cert39 : certifiedRow 39 = true := by decide
private theorem cert40 : certifiedRow 40 = true := by decide
private theorem cert41 : certifiedRow 41 = true := by decide
private theorem cert42 : certifiedRow 42 = true := by decide
private theorem cert43 : certifiedRow 43 = true := by decide
private theorem cert44 : certifiedRow 44 = true := by decide
private theorem cert45 : certifiedRow 45 = true := by decide
private theorem cert46 : certifiedRow 46 = true := by decide
private theorem cert47 : certifiedRow 47 = true := by decide
private theorem cert48 : certifiedRow 48 = true := by decide
private theorem cert49 : certifiedRow 49 = true := by decide
private theorem cert50 : certifiedRow 50 = true := by decide
private theorem cert51 : certifiedRow 51 = true := by decide
private theorem cert52 : certifiedRow 52 = true := by decide
private theorem cert53 : certifiedRow 53 = true := by decide
private theorem cert54 : certifiedRow 54 = true := by decide
private theorem cert55 : certifiedRow 55 = true := by decide
private theorem cert56 : certifiedRow 56 = true := by decide
private theorem cert57 : certifiedRow 57 = true := by decide
private theorem cert58 : certifiedRow 58 = true := by decide
private theorem cert59 : certifiedRow 59 = true := by decide
private theorem cert60 : certifiedRow 60 = true := by decide
private theorem cert61 : certifiedRow 61 = true := by decide
private theorem cert62 : certifiedRow 62 = true := by decide
private theorem cert63 : certifiedRow 63 = true := by decide
private theorem cert64 : certifiedRow 64 = true := by decide
private theorem cert65 : certifiedRow 65 = true := by decide
private theorem cert66 : certifiedRow 66 = true := by decide
private theorem cert67 : certifiedRow 67 = true := by decide
private theorem cert68 : certifiedRow 68 = true := by decide
private theorem cert69 : certifiedRow 69 = true := by decide
private theorem cert70 : certifiedRow 70 = true := by decide
private theorem cert71 : certifiedRow 71 = true := by decide
private theorem cert72 : certifiedRow 72 = true := by decide
private theorem cert73 : certifiedRow 73 = true := by decide
private theorem cert74 : certifiedRow 74 = true := by decide
private theorem cert75 : certifiedRow 75 = true := by decide
private theorem cert76 : certifiedRow 76 = true := by decide
private theorem cert77 : certifiedRow 77 = true := by decide
private theorem cert78 : certifiedRow 78 = true := by decide
private theorem cert79 : certifiedRow 79 = true := by decide
private theorem cert80 : certifiedRow 80 = true := by decide
theorem allCertified : ∀ i < 81, certifiedRow i = true
  | 0, _ => cert0
  | 1, _ => cert1
  | 2, _ => cert2
  | 3, _ => cert3
  | 4, _ => cert4
  | 5, _ => cert5
  | 6, _ => cert6
  | 7, _ => cert7
  | 8, _ => cert8
  | 9, _ => cert9
  | 10, _ => cert10
  | 11, _ => cert11
  | 12, _ => cert12
  | 13, _ => cert13
  | 14, _ => cert14
  | 15, _ => cert15
  | 16, _ => cert16
  | 17, _ => cert17
  | 18, _ => cert18
  | 19, _ => cert19
  | 20, _ => cert20
  | 21, _ => cert21
  | 22, _ => cert22
  | 23, _ => cert23
  | 24, _ => cert24
  | 25, _ => cert25
  | 26, _ => cert26
  | 27, _ => cert27
  | 28, _ => cert28
  | 29, _ => cert29
  | 30, _ => cert30
  | 31, _ => cert31
  | 32, _ => cert32
  | 33, _ => cert33
  | 34, _ => cert34
  | 35, _ => cert35
  | 36, _ => cert36
  | 37, _ => cert37
  | 38, _ => cert38
  | 39, _ => cert39
  | 40, _ => cert40
  | 41, _ => cert41
  | 42, _ => cert42
  | 43, _ => cert43
  | 44, _ => cert44
  | 45, _ => cert45
  | 46, _ => cert46
  | 47, _ => cert47
  | 48, _ => cert48
  | 49, _ => cert49
  | 50, _ => cert50
  | 51, _ => cert51
  | 52, _ => cert52
  | 53, _ => cert53
  | 54, _ => cert54
  | 55, _ => cert55
  | 56, _ => cert56
  | 57, _ => cert57
  | 58, _ => cert58
  | 59, _ => cert59
  | 60, _ => cert60
  | 61, _ => cert61
  | 62, _ => cert62
  | 63, _ => cert63
  | 64, _ => cert64
  | 65, _ => cert65
  | 66, _ => cert66
  | 67, _ => cert67
  | 68, _ => cert68
  | 69, _ => cert69
  | 70, _ => cert70
  | 71, _ => cert71
  | 72, _ => cert72
  | 73, _ => cert73
  | 74, _ => cert74
  | 75, _ => cert75
  | 76, _ => cert76
  | 77, _ => cert77
  | 78, _ => cert78
  | 79, _ => cert79
  | 80, _ => cert80
  | i+81, h => by omega


theorem complete (a b c : Nat) (ha : a < 81) (hb : b < 81) (hc : c < 81)
    (hab : edge a b = true) (hbc : edge b c = true) (hac : edge a c = true) :
    ∃ t, cert a b c t = true := by
  exact ⟨wit a b c, List.all_eq_true.mp (allCertified a ha) (b,c)
    (mem_triples a b c ha hb hc hab hbc hac)⟩
theorem completeSpec (a b c : Nat) (ha : a < 81) (hb : b < 81) (hc : c < 81)
    (hab : edgeSpec a b = true) (hbc : edgeSpec b c = true) (hac : edgeSpec a c = true) :
    ∃ t, cert a b c t = true := by
  apply complete a b c ha hb hc
  · rwa [edge_exact _ _ ha hb]
  · rwa [edge_exact _ _ hb hc]
  · rwa [edge_exact _ _ ha hc]
theorem four (x y z t : Nat) (h : [x,y,z,t].Nodup) : ([x,y,z,t].eraseDups.length == 4) = true := by
  simp [List.nodup_cons] at h
  obtain ⟨⟨hxy,hxz,hxt⟩,⟨hyz,hyt⟩,hzt⟩ := h
  simp [List.eraseDups_cons, Ne.symm hxy, Ne.symm hxz, Ne.symm hxt, Ne.symm hyz, Ne.symm hyt, Ne.symm hzt]
theorem six (u v w x y z : Nat) (h : [u,v,w,x,y,z].Nodup) :
 [u,v,w,x].Nodup ∧ [w,x,y,z].Nodup ∧ [u,v,y,z].Nodup := by
  simp [List.nodup_cons] at *
  grind

def allSix (a b c : Nat) : Prop := ∀ P ∈ cuts,
 [lookupSpec P a, lookupSpec (15-P) a, lookupSpec P b, lookupSpec (15-P) b,
  lookupSpec P c, lookupSpec (15-P) c].Nodup
theorem edges_of_six (a b c : Nat) (hab : a < b) (hbc : b < c) (h : allSix a b c) :
    edgeSpec a b = true ∧ edgeSpec b c = true ∧ edgeSpec a c = true := by
  have mk (x y : Nat) (hl : x < y) (H : ∀ P ∈ cuts,
      [lookupSpec P x, lookupSpec (15-P) x, lookupSpec P y, lookupSpec (15-P) y].Nodup) :
      edgeSpec x y = true := by
    simp only [edgeSpec, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hl, List.all_eq_true.mpr (fun P hP => four _ _ _ _ (H P hP))⟩
  exact ⟨mk a b hab (fun P hP => (six _ _ _ _ _ _ (h P hP)).1),
    mk b c hbc (fun P hP => (six _ _ _ _ _ _ (h P hP)).2.1),
    mk a c (Nat.lt_trans hab hbc) (fun P hP => (six _ _ _ _ _ _ (h P hP)).2.2)⟩

theorem finite_support_certificate (a b c : Nat) (hab : a < b) (hbc : b < c) (hc : c < 81)
   (h : allSix a b c) : ∃ t, certSpec a b c t = true := by
  obtain ⟨ab,bc,ac⟩ := edges_of_six a b c hab hbc h
  obtain ⟨t,ht⟩ := completeSpec a b c (by omega) (by omega) hc ab bc ac
  exact ⟨t, by simpa only [cert, certSpec, lookupFunctions] using ht⟩
theorem triangle_count : ((List.range 81).map (fun a => (triples a).length)).sum = 168 := by decide
#print axioms project_exact
#print axioms finite_support_certificate
#print axioms triangle_count
end OA9Third
