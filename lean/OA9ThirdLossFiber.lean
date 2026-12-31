import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

namespace OA9ThirdFiber

variable {S K : Type*} [CommRing S] [IsDomain S] [CommRing K]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Two fiber graph equations for one coordinate, reduced by the same map.
The first fiber contains the distinguished delta coordinate; the second misses it.
No assumption is made about the unreduced values of the correction coefficients. -/
theorem reverse_coefficient_vanishes
    (π : S →+* K) (Q : S) (hQ : Q ≠ 0) (w : S) (i₀ : ι)
    (x u : ι → S) (y v : κ → S)
    (hx : ∀ i, π (x i) = if i = i₀ then 1 else 0)
    (hy : ∀ k, π (y k) = 0)
    (hP : w = Q * ∑ i, x i * u i)
    (hH : w = Q * ∑ k, y k * v k) :
    π (u i₀) = 0 := by
  classical
  have e : (∑ i, x i * u i) = ∑ k, y k * v k :=
    mul_left_cancel₀ hQ (hP.symm.trans hH)
  have h := congrArg π e
  simpa [map_sum, map_mul, hx, hy, ite_mul] using h

omit [IsDomain S] in
/-- A first-order coefficient coming from an inverse block cannot vanish after
reduction if its signed numerator is not divisible by the square of the grid.
The underlying divisibility test is in S (e.g. a localization), not in ℚ. -/
theorem nonzero_reverse_of_second_order
    (π : S →+* K) (Q d coeff : S) (sign : Sˣ)
    (kernel_test : π coeff = 0 → Q ∣ coeff)
    (hfirst : Q ^ 2 ∣ d * (sign : S) - Q * coeff)
    (hval : ¬ Q ^ 2 ∣ d) : π coeff ≠ 0 := by
  intro h
  obtain ⟨t, ht⟩ := kernel_test h
  obtain ⟨s, hs⟩ := hfirst
  apply hval
  refine ⟨(s+t) * (↑(sign⁻¹) : S), ?_⟩
  calc
    d = (d * (sign : S)) * (↑(sign⁻¹) : S) := by simp [mul_assoc]
    _ = Q^2 * ((s+t) * (↑(sign⁻¹) : S)) := by
      have he : d * (sign : S) = Q^2 * (s+t) := by
        rw [ht] at hs
        linear_combination hs
      rw [he, mul_assoc]

#print axioms reverse_coefficient_vanishes
#print axioms nonzero_reverse_of_second_order
end OA9ThirdFiber
