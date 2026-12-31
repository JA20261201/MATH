import Std

/-! Finite index identification of the eight-cell binary orbit slice with
2-by-2 matrix multiplication. This does not assert any abstract border rank. -/
namespace Cycle19.BinarySlice

abbrev Pair := Bool × Bool

def row (z : Pair) : Pair := z

def middle (z : Pair) (e : Bool) : Pair := (z.1 != e, z.2)

def last (z : Pair) (e : Bool) : Pair := (z.1, z.2 != e)

def relabelMiddle (z : Pair) : Pair := (z.2, z.1 != z.2)

def relabelLast (z : Pair) : Pair := (z.1 != z.2, z.1)

def k (z : Pair) (e : Bool) : Bool := (z.1 != z.2) != e

theorem index_identity (i j e : Bool) :
    (row (i,j), relabelMiddle (middle (i,j) e), relabelLast (last (i,j) e)) =
      ((i,j),(j,k (i,j) e),(k (i,j) e,i)) := by
  cases i <;> cases j <;> cases e <;> decide

theorem bit_inverse (i j t : Bool) : k (i,j) ((i != j) != t) = t := by
  cases i <;> cases j <;> cases t <;> decide

theorem index_surjective (i j t : Bool) : ∃ e : Bool,
    (row (i,j), relabelMiddle (middle (i,j) e), relabelLast (last (i,j) e)) =
      ((i,j),(j,t),(t,i)) := by
  refine ⟨(i != j) != t, ?_⟩
  rw [index_identity, bit_inverse]

theorem signs_factor (i j e : Bool) : e = ((i != j) != k (i,j) e) := by
  cases i <;> cases j <;> cases e <;> decide

/- The evaluations below are the published integer equation values,
not the polynomial ideal-membership theorem. -/
theorem published_gcd : Nat.gcd (5*69332245782016022615247261570208505413020193878724712262)
    (2*730140480) = 270 := by decide

end Cycle19.BinarySlice
#print axioms Cycle19.BinarySlice.index_identity
#print axioms Cycle19.BinarySlice.bit_inverse
#print axioms Cycle19.BinarySlice.index_surjective
#print axioms Cycle19.BinarySlice.signs_factor
#print axioms Cycle19.BinarySlice.published_gcd
