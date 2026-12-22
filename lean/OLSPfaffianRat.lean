import Std

/-! A standalone kernel proof of the matching expansion used in OLS3 §4.2.
    The matrices are rational-valued, indexed on the used positions 0,1. -/
namespace OLS3.RationalLower

abbrev M := Nat → Nat → Rat

/-- The upper triangular blocks of the alternating matrix
  [0 C -Bᵀ; -Cᵀ 0 A; B -Aᵀ 0]. Pfaffians only use upper entries. -/
noncomputable def upper (A B C : M) (i j : Nat) : Rat :=
  if i < 2 then
    if j < 2 then 0 else if j < 4 then C i (j-2) else -(B (j-4) i)
  else if i < 4 then
    if j < 4 then 0 else A (i-2) (j-4)
  else 0

/-- Pair the first remaining index with each subsequent index, alternating sign. -/
noncomputable def partners (a : M) (i : Nat) (rec : List Nat → Rat) :
    List Nat → List Nat → Rat
  | _, [] => 0
  | left, j :: right =>
    a i j * rec (left.reverse ++ right) - partners a i rec (j :: left) right

/-- Standard perfect-matching recursion for the Pfaffian; n counts pairs. -/
noncomputable def pf (a : M) : Nat → List Nat → Rat
  | 0, [] => 1
  | n+1, i::is => partners a i (pf a n) [] is
  | _, _ => 0

/-- Explicit signed sum over the binary cube. -/
noncomputable def cube (f : Nat → Nat → Nat → Rat) : Rat :=
  f 0 0 0 - f 0 0 1 - f 0 1 0 + f 0 1 1 -
  f 1 0 0 + f 1 0 1 + f 1 1 0 - f 1 1 1

noncomputable def obstruction (A B C : M) : Rat :=
  cube (fun i j k => A i j * B (1-j) k * C (1-k) (1-i))

theorem pf_expansion (A B C : M) :
    pf (upper A B C) 3 [0,1,2,3,4,5] = obstruction A B C := by
  simp [pf, partners, upper, obstruction, cube, List.reverse, List.reverseAux]
  <;> grind

/-- Fill the lower triangle by skew symmetry. -/
noncomputable def skew (A B C : M) (i j : Nat) : Rat :=
  if i < j then upper A B C i j else if j < i then -(upper A B C j i) else 0

/-- Laplace expansion along rows, independently of the Pfaffian calculation. -/
noncomputable def laplace (a : M) : List Nat → List Nat → Rat
  | [], [] => 1
  | [], _::_ => 0
  | i::is, js => partners a i (laplace a is) [] js

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
theorem det_six (A B C : M) :
    laplace (skew A B C) [0,1,2,3,4,5] [0,1,2,3,4,5] =
      obstruction A B C * obstruction A B C := by
  simp [laplace, partners, skew, upper, obstruction, cube, List.reverse, List.reverseAux]
  <;> grind

theorem det_six_zero_iff (A B C : M) :
    laplace (skew A B C) [0,1,2,3,4,5] [0,1,2,3,4,5] = 0 ↔
      obstruction A B C = 0 := by
  rw [det_six]
  constructor
  · intro h
    grind
  · intro h
    simp [h]

#print axioms det_six_zero_iff
#print axioms pf_expansion

end OLS3.RationalLower
