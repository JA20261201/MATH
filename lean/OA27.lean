import Std

/-! Explicit odd closed walks in the q=27 quotient graphs.
The ternary expansion uses least significant digit first. -/
namespace OA27
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
private def alphabet := List.range 27
private def pi : List Nat := [0,1,7,3,22,25,21,2,18,9,20,15,26,13,24,11,23,19,8,17,10,6,4,16,14,5,12]
private def add (x y : Nat) : Nat :=
  (x % 3 + y % 3) % 3 +
  3 * ((x/3 % 3 + y/3 % 3) % 3) + 9 * ((x/9 + y/9) % 3)
private def neg (x : Nat) := add x x
private def rep (s d : Nat) : Nat := min d (min (add d s) (add d (neg s)))
private def reps (s : Nat) := alphabet.filter fun d => rep s d == d
private def directions := alphabet.filter fun s => s != 0 && s < neg s

theorem matching : pi.length = 27 ∧ alphabet.all (fun d =>
    pi[d]! < 27 && pi[pi[d]!]! == d &&
    (let m := neg (add d pi[d]!); pi[m]! == m)) = true := by decide
theorem fixedLetters : alphabet.filter (fun i => pi[i]! == i) = [0,1,3,9,13] := by decide
theorem directionsComplete : directions.length = 13 ∧
    (alphabet.drop 1).all (fun s => directions.contains (min s (neg s))) = true := by decide

/-- Each step is the *source letter* d of an oriented edge from
the class of d to the class of pi(d). Fixed letters give no edges. -/
private def travel (s : Nat) : Nat → List Nat → Option Nat
  | u, [] => some u
  | u, d :: ds =>
    if d < 27 && pi[d]! != d && rep s d == u then travel s (rep s pi[d]!) ds
    else none

private def witnesses : List (Nat × List (List Nat)) := [
  (1,[[2,6,23,15,10,18,7],[4,21,8,20,11,16,22],[6,23,15,10,18],[10,19,15],[12,25,4,21,8,20,11,16,22,5,24],[15,10,19],[19,15,10],[21,8,20,11,16],[25,4,21,8,20,11,16,22,5]]),
  (3,[[6,18,2,4,19,14,21],[4,25,2],[2,4,25],[15,14,18,2,4,19,11],[10,26,15,14,18,2,4,19,11,12,20],[14,18,2,4,19],[18,2,4,19,14],[22,7,5],[26,15,14,18,2,4,19,11,12]]),
  (4,[[4,26,11,14,23,12,18],[5,20,14,23,11,10,21],[2],[17,23,11,14,19],[14,23,11],[11,14,23],[26,11,14,23,12],[23,11,14],[20,14,23,11,10]]),
  (5,[[5,23,14,22,2],[8,23,14,22,2,5,18],[2,5,23,14,22],[14,22,2,5,23],[10,22,2,5,23,14,20],[11],[23,14,22,2,5],[19,10,24,16,25,7,6],[22,2,5,23,14]]),
  (9,[[18,17,10,11,6,12,8],[10,11,6,12,17],[11,6,12,17,10],[12,17,10,11,6],[4],[5,7,20,19,26,21,24],[6,12,17,10,11],[7,11,6,12,17,10,2],[17,10,11,6,12]]),
  (10,[[10],[11,25,12,6,4,5,8],[2,24,4,12,6,14,7],[23,6,4,12,16],[4,12,6],[12,6,4],[6,4,12],[24,4,12,6,14],[25,12,6,4,5]]),
  (11,[[11,7,18,24,22,12,15],[20,2,26,4,14,8,10],[2,26,4,14,8],[14,16,4],[4,14,16],[5,17,11,7,18,24,22,12,15,19,6],[17,11,7,18,24,22,12,15,19],[7,18,24,22,12],[16,4,14]]),
  (12,[[12,2,10,17,4,7,14],[25,17,4,10,5],[2,10,17,4,7],[15,23,4,10,17,16,8],[4,10,17],[17,4,10],[6],[10,17,4],[23,4,10,17,16]]),
  (13,[[26,2,11,5,12],[14],[2,11,5],[16,6,7,25,15,21,10],[17,5,2,11,19],[5,2,11],[6,7,25,15,21],[7,25,15],[8,17,5,2,11,19,4]]),
  (14,[[25,18,10,4,6,8,5],[12],[2,23,18,10,4,6,8,5,14],[17],[4,6,10],[18,10,4,6,8],[6,10,4],[23,18,10,4,6,8,16],[10,4,6]]),
  (15,[[15,26,6],[22,10,8,6,15,5,4],[23,22,10,8,6,15,5,4,16],[24,8,6,15,5,10,14],[10,8,6,15,5],[11,21,12],[6,15,26],[7,23,22,10,8,6,15,5,4,16,2],[8,6,15,5,10]]),
  (16,[[16],[17,8,7,15,24,18,19],[2,14,4],[26,8,7,15,24,18,12],[4,2,14],[5],[6,17,8,7,15,24,18,12,10],[7,15,24],[8,7,15,24,18]]),
  (17,[[17,6,2,12,4],[15,25,10,7,16],[2,12,4,17,6],[11,23,2,20,5],[4,17,6,2,12],[5,11,23,2,20],[6,2,12,4,17],[7,16,15,25,10],[8]])]

private def verify (item : Nat × List (List Nat)) : Bool :=
  let s := item.1
  let ps := item.2
  let vs := reps s
  vs.length == 9 && ps.length == 9 &&
  alphabet.all (fun d => vs.contains (rep s d)) &&
  (vs.zip ps).all (fun p => p.2.length % 2 == 1 && travel s p.1 p.2 == some p.1)

theorem allWalks : witnesses.map Prod.fst = directions ∧
    witnesses.all verify = true := by decide

/-- A closed base walk lifts to a closed walk after at most nine
repetitions in the argument of the note. Nine preserves odd parity. -/
theorem oddTimesNine (n : Nat) (h : n % 2 = 1) : 9*n % 2 = 1 := by omega

theorem rankNumbers : 27 * (5+11) = 432 ∧ 27 * 5 + 27 * 11 / 3 = 234 ∧
    234 + 3 * 27 * 2 < 432 + 2 ∧ 27 * 5 + 4 * (27 * 11 / 3) = 531 := by decide

#print axioms matching
#print axioms fixedLetters
#print axioms directionsComplete
#print axioms allWalks
#print axioms oddTimesNine
#print axioms rankNumbers
end OA27
