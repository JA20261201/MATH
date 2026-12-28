import Cycle17HeightScalar

/-! Analytic transfer for the two-sided lattice-height theorem. The exterior-lattice
identities and singular-value hypotheses are inputs, not formalized here. -/
namespace Cycle17.Height

open Cycle17.HeightScalar

theorem finite_log_budget {d H : ℝ} (hd : 2 ≤ d) {ι : Type*} (S : Finset ι)
    (x : ι → ℝ) (hx : ∀ i ∈ S, 0 < x i)
    (hheight : -2 * Real.log H ≤ ∑ i ∈ S, Real.log (x i)) :
    ∑ i ∈ S, Real.log (d + Real.sqrt (x i)) ≤
      (∑ i ∈ S, x i) * Real.log (d+1) + 2*B d*Real.log H := by
  have h := Finset.sum_le_sum fun i hi => height_scalar hd (hx i hi)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at h
  have hh := mul_le_mul_of_nonneg_left hheight (B_nonneg hd)
  linarith

theorem two_sided_transfer {d H K R T v a b : ℝ} 
    (hindex : Real.log v = Real.log T + Real.log H + Real.log K)
    (hr : Real.log v ≤ a*Real.log d + R*Real.log (d+1) + 2*B d*Real.log H)
    (hl : Real.log v ≤ b*Real.log d + R*Real.log (d+1) + 2*B d*Real.log K) :
    Real.log T ≤ ((a+b)/2)*Real.log d + R*Real.log (d+1)
      + (B d-1)*(Real.log H + Real.log K) := by
  nlinarith

theorem binary_endpoint {T H K a b : ℝ} (R k : ℕ) (hT : 0<T)
    (hH : 1≤H) (hK : 1≤K) (ha : a≤k) (hb : b≤k)
    (h : Real.log T ≤ ((a+b)/2)*Real.log 2 + (R:ℝ)*Real.log 3
      + (B 2-1)*(Real.log H + Real.log K)) :
    T ≤ (2:ℝ)^k * 3^R := by
  have hpen := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr shift_two_height_penalty.le)
    (add_nonneg (Real.log_nonneg hH) (Real.log_nonneg hK))
  have hcoeff := mul_le_mul_of_nonneg_right (show (a+b)/2 ≤ (k:ℝ) by linarith)
    (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  apply (Real.log_le_log_iff hT (by positivity : (0:ℝ)<2^k*3^R)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith

#print axioms finite_log_budget
#print axioms two_sided_transfer
#print axioms binary_endpoint
end Cycle17.Height

