import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Scalar final obstruction used after obtaining the signed-path operator bound.
The matrix-to-scalar Schur-complement reduction is a separate premise here. -/
namespace RezeYeo

/-- The elementary strict gap needed in the boundary t = 2d, d >= 4. -/
theorem schurGap (d a : ℝ) (hd : 4 ≤ d) :
    (2*d-a^2)/(2*(d-1)) < d - |a| := by
  have hden : 0 < 2*(d-1) := by linarith
  apply (div_lt_iff₀ hden).2
  have hab : |a|^2 = a^2 := sq_abs a
  have hs : 0 ≤ (|a| - (d-1))^2 := sq_nonneg _
  have hdpos : 0 ≤ d - 4 := by linarith
  have hdpoly : 0 ≤ (d-4)^2 := sq_nonneg _
  nlinarith

/-- If the actual Schur reduction yields the stated norm bound, a row/column
with incident energy 2d cannot make the larger matrix singular. This verifies
the final scalar inference, not the missing norm or decomposition hypotheses. -/
theorem schurIncidentImpossible (d a s : ℝ) (hd : 4 ≤ d)
    (hschur : d+a = s)
    (hbound : |s| ≤ (2*d-a^2)/(2*(d-1))) : False := by
  have hlow : d - |a| ≤ |d+a| := by
    linarith [le_abs_self (d+a), neg_le_abs a]
  rw [hschur] at hlow
  have hg := schurGap d a hd
  linarith

#print axioms schurGap
#print axioms schurIncidentImpossible

end RezeYeo

open scoped BigOperators
namespace RezeYeo

/-- A partially defined, injective coordinate routing cannot increase energy.
This is the squared-norm fact used for disjoint signed paths; the connection
to Yeo's concrete path predicate still needs an explicit lemma. -/
theorem partialRoutingEnergy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ι) (x : ι → ℝ)
    (hf : Set.InjOn f (↑S : Set ι)) :
    (∑ i ∈ S, (x (f i))^2) ≤ ∑ i, (x i)^2 := by
  classical
  calc
    (∑ i ∈ S, (x (f i))^2) = ∑ j ∈ S.image f, (x j)^2 := by
      exact (Finset.sum_image (f := fun j => (x j)^2) hf).symm
    _ ≤ ∑ i, (x i)^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i hi hni
      exact sq_nonneg _

#print axioms partialRoutingEnergy
end RezeYeo

namespace RezeYeo

/-- A Schur reduction may be performed directly on a kernel vector.
Here z is the absolute value of the deleted coordinate, x is the norm of
the remaining vector, and u,v are norms of the two off-diagonal blocks.
The inequalities are the matrix Cauchy-Schwarz and path norm estimates;
this lemma closes their scalar consequence. -/
theorem kernelScalarImpossible (d a z x u v : ℝ)
    (hd : 4 ≤ d) (hz : 0 < z) (hu : 0 ≤ u)
    (h₁ : |d+a| *z ≤ u*x) (h₂ : (d-1)*x ≤ v*z)
    (henergy : a^2+u^2+v^2 ≤ 2*d) : False := by
  have hd1 : 0 ≤ d-1 := by linarith
  have h₃ := mul_le_mul_of_nonneg_right h₁ hd1
  have h₄ := mul_le_mul_of_nonneg_left h₂ hu
  have h₅ : (|d+a| *(d-1))*z ≤ (u*v)*z := by
    calc
      (|d+a| *(d-1))*z = (|d+a| *z)*(d-1) := by ring
      _ ≤ (u*x)*(d-1) := h₃
      _ = u*((d-1)*x) := by ring
      _ ≤ u*(v*z) := h₄
      _ = (u*v)*z := by ring
  have h₆ : |d+a| *(d-1) ≤ u*v := le_of_mul_le_mul_right h₅ hz
  have hden : 0 < 2*(d-1) := by linarith
  have huv : 2*u*v ≤ u^2+v^2 := by nlinarith [sq_nonneg (u-v)]
  have hbound : |d+a| ≤ (2*d-a^2)/(2*(d-1)) := by
    apply (le_div_iff₀ hden).2
    nlinarith [h₆, huv, henergy]
  exact schurIncidentImpossible d a (d+a) hd rfl hbound

#print axioms kernelScalarImpossible
end RezeYeo
