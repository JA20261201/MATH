import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace YeoTorsionKernel
open Polynomial Matrix
variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

/-- The polynomial divisibility identity evaluated in the (possibly
noncommutative) ring of integral square matrices. -/
theorem polynomial_factor (A : Mat n) (d : ℤ) (p : ℤ[X]) :
    ∃ R : Mat n, aeval A p - (p.eval (-d)) • (1 : Mat n)
      = (A + d • (1 : Mat n)) * R := by
  obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := -d)
  refine ⟨aeval A r, ?_⟩
  have h := congrArg (aeval A : ℤ[X] →ₐ[ℤ] Mat n) hr
  simp only [map_sub, map_mul, aeval_X, aeval_C] at h
  simpa using h

/-- Polynomial maps preserve the correction image by commuting with it. -/
theorem polynomial_commutes (A : Mat n) (d : ℤ) (p : ℤ[X]) :
    Commute (A + d • (1 : Mat n)) (aeval A p) := by
  have h := (Commute.all (X + C d) p).map (aeval A : ℤ[X] →ₐ[ℤ] Mat n)
  simpa only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using h

/-- If the class of z is killed by p(A) in coker(A+dI), then it is
killed by the integer p(-d), with an explicit integral vector witness.
No nonsingularity hypotheses are required. -/
theorem torsion_transfer (A : Mat n) (d : ℤ) (p : ℤ[X])
    (z w : Fin n → ℤ)
    (h : (aeval A p) *ᵥ z = (A + d • (1 : Mat n)) *ᵥ ((aeval A p) *ᵥ w)) :
    ∃ v : Fin n → ℤ, p.eval (-d) • z = (A + d • (1 : Mat n)) *ᵥ v := by
  obtain ⟨R, hR⟩ := polynomial_factor A d p
  refine ⟨(aeval A p) *ᵥ w - R *ᵥ z, ?_⟩
  have he := congrArg (fun M : Mat n => M *ᵥ z) hR
  simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at he
  rw [mulVec_sub]
  rw [h] at he
  exact eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp he).symm)

#print axioms polynomial_factor
#print axioms polynomial_commutes
#print axioms torsion_transfer
end YeoTorsionKernel
