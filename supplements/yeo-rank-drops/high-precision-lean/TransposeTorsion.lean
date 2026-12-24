import TorsionKernel
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace YeoTransposeTorsion
open Matrix Polynomial
open YeoTorsionKernel
variable {n : ℕ}

/-- Transpose is injective on the integral image of A. -/
theorem transpose_mul_image_eq_zero (A : Mat n) (v : Fin n → ℤ)
    (h : Aᵀ *ᵥ (A *ᵥ v) = 0) : A *ᵥ v = 0 := by
  apply dotProduct_self_eq_zero.mp
  rw [← dotProduct_transpose_mulVec A v (A *ᵥ v), h, dotProduct_zero]

/-- Left multiplication by Aᵀ preserves the integer kernel of p(A)
whenever the polynomial has a factor X. -/
theorem ker_transpose_poly (A : Mat n) (p : ℤ[X]) (hp : X ∣ p)
    (v : Fin n → ℤ) :
    (Aᵀ * aeval A p) *ᵥ v = 0 ↔ (aeval A p) *ᵥ v = 0 := by
  obtain ⟨r, hr⟩ := hp
  have hfac : aeval A p = A * aeval A r := by rw [hr, map_mul, aeval_X]
  rw [← mulVec_mulVec, hfac, ← mulVec_mulVec]
  exact ⟨transpose_mul_image_eq_zero A _, fun h => by rw [h, mulVec_zero]⟩

/-- Positive powers are a special case of kernel preservation. -/
theorem ker_transpose_power (A : Mat n) (j : ℕ) (hj : 1 ≤ j)
    (v : Fin n → ℤ) :
    (Aᵀ * A^j) *ᵥ v = 0 ↔ A^j *ᵥ v = 0 := by
  have hp : (X : ℤ[X]) ∣ X^j := dvd_pow_self X (by omega)
  simpa only [map_pow, aeval_X] using ker_transpose_poly A (X^j) hp v

/-- If B=Aᵀ p(A), with X dividing p, two integral vectors equal modulo
the image of B(A+dI) force their p(-d) multiple to vanish modulo the
image of A+dI. This does not assume Aᵀ commutes with A. -/
theorem torsion_transfer_left (A : Mat n) (d : ℤ) (p : ℤ[X]) (hp : X ∣ p)
    (z w : Fin n → ℤ)
    (h : (Aᵀ * aeval A p) *ᵥ z =
      (Aᵀ * aeval A p) *ᵥ ((A + d • (1 : Mat n)) *ᵥ w)) :
    ∃ v : Fin n → ℤ, p.eval (-d) • z = (A + d • (1 : Mat n)) *ᵥ v := by
  let C := A + d • (1 : Mat n)
  let u := z - C *ᵥ w
  have hu : (Aᵀ * aeval A p) *ᵥ u = 0 := by
    simp only [u, mulVec_sub, C, h, sub_self]
  have hpu := (ker_transpose_poly A p hp u).mp hu
  obtain ⟨R, hR⟩ := polynomial_factor A d p
  have he := congrArg (fun N : Mat n => N *ᵥ u) hR
  simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hpu, zero_sub] at he
  change -(p.eval (-d) • u) = C *ᵥ (R *ᵥ u) at he
  refine ⟨p.eval (-d) • w - R *ᵥ u, ?_⟩
  change p.eval (-d) • z = C *ᵥ (p.eval (-d) • w - R *ᵥ u)
  rw [mulVec_sub, mulVec_smul, ← he, sub_neg_eq_add]
  rw [show z = u + C *ᵥ w by simp [u]]
  rw [smul_add, add_comm]

#print axioms transpose_mul_image_eq_zero
#print axioms ker_transpose_poly
#print axioms ker_transpose_power
#print axioms torsion_transfer_left
end YeoTransposeTorsion
