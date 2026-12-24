import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace YeoProjectionRemoval
open Matrix
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

/-- Integer squared Frobenius norm, evaluated without real square roots. -/
def energy (A : Matrix ι ι ℤ) : ℤ := ∑ i, ∑ j, (A i j)^2

/-- An integral scaled orthogonal projection has energy d times its trace. -/
theorem projection_energy (M : Matrix ι ι ℤ) (d : ℤ)
    (hs : Mᵀ = M) (hM : M * M = d • M) :
    energy M = d * M.trace := by
  have hsym (i j : ι) : M j i = M i j :=
    congrArg (fun N : Matrix ι ι ℤ => N i j) hs
  unfold energy Matrix.trace
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hm := congrArg (fun N : Matrix ι ι ℤ => N i i) hM
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hm
  simpa only [hsym i, pow_two, Matrix.diag_apply] using hm

/-- Removing an integral scaled orthogonal projection onto the −d
eigenspace costs exactly the projection's squared Frobenius energy.
No hypothesis on the other eigenvalues is necessary. -/
theorem energy_remove (A M : Matrix ι ι ℤ) (d : ℤ)
    (hs : Mᵀ = M) (hM : M * M = d • M)
    (hA : A * M = (-d) • M) :
    energy (A + M) + energy M = energy A := by
  have hsym (i j : ι) : M j i = M i j :=
    congrArg (fun N : Matrix ι ι ℤ => N i j) hs
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hm := congrArg (fun N : Matrix ι ι ℤ => N i i) hM
  have ha := congrArg (fun N : Matrix ι ι ℤ => N i i) hA
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hsym i, ← pow_two] at hm ha
  calc
    (∑ j, ((A + M) i j)^2) + ∑ j, (M i j)^2
        = (∑ j, (A i j)^2) + 2 * (∑ j, A i j * M i j) + 2 * (∑ j, (M i j)^2) := by
          simp only [Matrix.add_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    _ = ∑ j, (A i j)^2 := by rw [ha, hm]; ring

#print axioms projection_energy
#print axioms energy_remove
end YeoProjectionRemoval
