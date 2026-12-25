import LongWalkSpectrum
namespace LongJoinEnergy
/-- Turning the actual pair-charge bound into an exact linear energy threshold.
If a deficient matrix costs a bad-diagonal charge and a quadratic pair charge,
the latter cannot be cheaper under the stated strict incidence budget. -/
theorem energy_eq_and_off_zero (n r j d2 E a f l M B : ℕ)
    (hj : j ≤ n) (hr : r ≤ n-j)
    (hrank : n ≤ r+a+l)
    (he : d2*a+f ≤ E)
    (hav : M*l ≤ B*f*(f-1))
    (hcut : B*d2*(j*d2-1) < M)
    (hsmall : E ≤ j*d2) : E = j*d2 ∧ f=0 := by
  have hjal : j ≤ a+l := by omega
  by_cases ha : j ≤ a
  · have hlow : j*d2 ≤ d2*a := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left d2 ha
    omega
  · have hL : 0 < j-a := by omega
    have hsum : a+(j-a)=j := Nat.add_sub_of_le (by omega)
    have hmul : d2*a + d2*(j-a) = j*d2 := by rw [← Nat.mul_add,hsum,Nat.mul_comm]
    have hf : f ≤ d2*(j-a) := by omega
    have hf' : f-1 ≤ j*d2-1 := by omega
    have hlow : M*(j-a) ≤ M*l := Nat.mul_le_mul_left _ (by omega)
    have hu : B*f*(f-1) ≤ B*(d2*(j-a))*(j*d2-1) := by gcongr
    have hlt : B*(d2*(j-a))*(j*d2-1) < M*(j-a) := by
      calc
        _ = (B*d2*(j*d2-1))*(j-a) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right hcut hL
    omega
end LongJoinEnergy
#print axioms LongJoinEnergy.energy_eq_and_off_zero
