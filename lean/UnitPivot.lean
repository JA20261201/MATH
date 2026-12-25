import Std

namespace Yeo.UnitPivot

/-- Multiplication by the pivot sign; its own inverse. -/
def sign (neg : Bool) (x : Int) : Int := if neg then -x else x

variable {I J : Type}
abbrev Block (I : Type) := Int × (I → Int)

def col (neg : Bool) (r : (I → Int) → Int) (v : Block I) : Block I :=
  (v.1 - sign neg (r v.2), v.2)
def colInv (neg : Bool) (r : (I → Int) → Int) (v : Block I) : Block I :=
  (v.1 + sign neg (r v.2), v.2)
def row (neg : Bool) (c : J → Int) (w : Block J) : Block J :=
  (sign neg w.1, fun j => w.2 j - c j * sign neg w.1)
def rowInv (neg : Bool) (c : J → Int) (w : Block J) : Block J :=
  (sign neg w.1, fun j => w.2 j + c j * w.1)

theorem col_left (n : Bool) (r : (I → Int) → Int) (v : Block I) :
    colInv n r (col n r v) = v := by simp [colInv, col]
theorem col_right (n : Bool) (r : (I → Int) → Int) (v : Block I) :
    col n r (colInv n r v) = v := by simp [colInv, col]
theorem row_left (n : Bool) (c : J → Int) (w : Block J) :
    rowInv n c (row n c w) = w := by cases n <;> simp [row, rowInv, sign]
theorem row_right (n : Bool) (c : J → Int) (w : Block J) :
    row n c (rowInv n c w) = w := by cases n <;> simp [row, rowInv, sign]

def A (n : Bool) (r : (I → Int) → Int) (c : J → Int)
    (D : (I → Int) → J → Int) (v : Block I) : Block J :=
  (sign n v.1 + r v.2, fun j => c j * v.1 + D v.2 j)

def schur (n : Bool) (r : (I → Int) → Int) (c : J → Int)
    (D : (I → Int) → J → Int) (y : I → Int) (j : J) : Int :=
  D y j - c j * sign n (r y)

theorem diagonalize (n : Bool) (r : (I → Int) → Int) (c : J → Int)
    (D : (I → Int) → J → Int) (v : Block I) :
    row n c (A n r c D (col n r v)) = (v.1, schur n r c D v.2) := by
  cases n <;> apply Prod.ext <;> (try funext j) <;>
    simp [row, col, A, schur, sign, Int.mul_sub] <;> grind

/-- An actual integer matrix, represented by finite ordered column indices. -/
def dot (cols : List I) (r y : I → Int) : Int :=
  (cols.map (fun i => r i * y i)).sum

theorem dot_schur (n : Bool) (cols : List I) (r d y : I → Int) (c : Int) :
    dot cols d y - c * sign n (dot cols r y) =
      dot cols (fun i => d i - c * sign n (r i)) y := by
  induction cols with
  | nil => cases n <;> simp [dot, sign]
  | cons a xs ih =>
    cases n <;> simp [dot, sign] at * <;> grind

theorem matrix_diagonalize (n : Bool) (cols : List I) (r : I → Int) (c : J → Int)
    (D : J → I → Int) (v : Block I) :
    row n c (A n (dot cols r) c (fun y j => dot cols (D j) y) (col n (dot cols r) v)) =
      (v.1, fun j => dot cols (fun i => D j i - c j * sign n (r i)) v.2) := by
  rw [diagonalize]
  congr 1
  funext j
  exact dot_schur n cols r (D j) v.2 (c j)

#print axioms col_left
#print axioms col_right
#print axioms row_left
#print axioms row_right
#print axioms diagonalize
#print axioms dot_schur
#print axioms matrix_diagonalize
end Yeo.UnitPivot
