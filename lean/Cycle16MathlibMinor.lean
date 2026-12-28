import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Standard Matrix.det companion: exact quotient of an arbitrary rank-slot
minor of A = L diag(s) R over the integers. No preselected minor is assumed
nonzero except in the stated size corollary. -/
namespace Cycle16.MathlibMinor
open scoped BigOperators

variable {I J : Type*} {r : Nat}

/-- An arbitrary selected r by r minor factors into the product of the two
selected square determinants times the product of the r diagonal entries.
In particular repeated row or column selectors need not be excluded. -/
theorem smith_minor_exact (A : Matrix I J ℤ) (L : Matrix I (Fin r) ℤ)
    (s : Fin r → ℤ) (R : Matrix (Fin r) J ℤ)
    (h : A = L * Matrix.diagonal s * R) (ρ : Fin r → I) (κ : Fin r → J) :
    (A.submatrix ρ κ).det = (∏ i, s i) * ((L.submatrix ρ id).det * (R.submatrix id κ).det) := by
  subst A
  change ((L.submatrix ρ id * Matrix.diagonal s) * R.submatrix id κ).det = _
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  ac_rfl

theorem smith_minor_dvd (A : Matrix I J ℤ) (L : Matrix I (Fin r) ℤ)
    (s : Fin r → ℤ) (R : Matrix (Fin r) J ℤ)
    (h : A = L * Matrix.diagonal s * R) (ρ : Fin r → I) (κ : Fin r → J) :
    (∏ i, s i) ∣ (A.submatrix ρ κ).det :=
  ⟨_, smith_minor_exact A L s R h ρ κ⟩

theorem smith_minor_natAbs (A : Matrix I J ℤ) (L : Matrix I (Fin r) ℤ)
    (s : Fin r → ℤ) (R : Matrix (Fin r) J ℤ)
    (h : A = L * Matrix.diagonal s * R) (ρ : Fin r → I) (κ : Fin r → J)
    (hn : (A.submatrix ρ κ).det ≠ 0) :
    (∏ i, s i).natAbs ≤ (A.submatrix ρ κ).det.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (Int.natAbs_dvd_natAbs.mpr (smith_minor_dvd A L s R h ρ κ))

#print axioms smith_minor_exact
#print axioms smith_minor_dvd
#print axioms smith_minor_natAbs
end Cycle16.MathlibMinor
