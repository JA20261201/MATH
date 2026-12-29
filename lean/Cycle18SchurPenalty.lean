import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Scalar and abstract log-budget consequences of the Schur envelope.
The orthogonal Schur decomposition and maximal-minor lattice geometry remain
mathematical hypotheses of the transfer theorem. -/
namespace Cycle18.SchurPenalty

noncomputable def B (d : ℝ) := Real.log (d+1) - 1/(2*(d+1))

theorem logd_lt_B {d : ℝ} (hd : 2 ≤ d) : Real.log d < B d := by
  have hp : 0 < d := by linarith
  have hp1 : 0 < d+1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hp hp1)
  rw [Real.log_div hp.ne' hp1.ne'] at h
  have hdiv : d/(d+1)-1 = -(1/(d+1)) := by field_simp; ring
  rw [hdiv] at h
  have hpos : 0 < 1/(d+1) := by positivity
  have heq : 1/(2*(d+1)) = (1/(d+1))/2 := by field_simp
  unfold B
  rw [heq]
  linarith

theorem tangent_nonzero {d x : ℝ} (hd : 2 ≤ d) (hx : 0 ≤ x) :
    Real.log (d+Real.sqrt x) ≤ Real.log (d+1) + (x-1)/(2*(d+1)) := by
  have hd1 : 0 < d+1 := by linarith
  have hn : 0 < d + Real.sqrt x := by positivity
  have ht := Real.log_le_sub_one_of_pos (div_pos hn hd1)
  rw [Real.log_div hn.ne' hd1.ne'] at ht
  have hs := Real.sq_sqrt hx
  have hsq := sq_nonneg (Real.sqrt x-1)
  have hfrac : (d+Real.sqrt x)/(d+1)-1 ≤ (x-1)/(2*(d+1)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(d+1))).mpr
    field_simp
    nlinarith
  linarith

theorem tangent_zero {d x : ℝ} (hd : 2≤d) (hx : 0≤x) :
    Real.log (d^2+x)/2 ≤ Real.log d + x/(2*d^2) := by
  have hp : 0 < d := by linarith
  have hn : 0 < d^2+x := by positivity
  have hd2 : 0 < d^2 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hn hd2)
  rw [Real.log_div hn.ne' hd2.ne', Real.log_pow] at h
  have heq : (d^2+x)/d^2-1 = x/d^2 := by field_simp; ring
  rw [heq] at h
  have heq2 : x/(2*d^2) = (x/d^2)/2 := by field_simp
  rw [heq2]
  norm_num at h
  linarith

theorem schur_transfer {d E0 E1 R T v J : ℝ} (nu k : ℕ)
    (hd : 2≤d) (hE0 : 0≤E0) (hR : R=E0+E1)
    (hindex : Real.log v=Real.log T+Real.log J)
    (hbound : Real.log v ≤ (nu:ℝ)*Real.log d + E0/(2*d^2)
        + (k:ℝ)*Real.log (d+1) + (E1-k)/(2*(d+1))) :
    Real.log T ≤ (nu:ℝ)*Real.log d + R*Real.log (d+1)
      - B d*(R-k) - Real.log J := by
  have hp : 0 < d := by linarith
  have hden : d+1 ≤ d^2 := by nlinarith
  have hcmp : E0/(2*d^2) ≤ E0/(2*(d+1)) :=
    div_le_div_of_nonneg_left hE0 (by positivity) (by linarith)
  have heq : E0/(2*(d+1)) + (E1-(k:ℝ))/(2*(d+1)) =
      (R-(k:ℝ))/(2*(d+1)) := by rw [hR]; ring
  unfold B
  have hx : R*Real.log (d+1) - (Real.log (d+1)-1/(2*(d+1)))*(R-(k:ℝ)) =
      (k:ℝ)*Real.log (d+1)+(R-(k:ℝ))/(2*(d+1)) := by ring
  linarith [hx]

theorem first_nullity_certificate {d T J : ℝ} (R nu k1 k : ℕ)
    (hd : 2≤d) (hT : 0<T)
    (hbound : Real.log T ≤ (nu:ℝ)*Real.log d+(R:ℝ)*Real.log (d+1)
        - B d*((R:ℝ)-k)-Real.log J)
    (hcert : (nu:ℝ)*Real.log d - (k1:ℝ)*Real.log d ≤
        B d*((R:ℝ)-k)+Real.log J) :
    T ≤ d^k1*(d+1)^R := by
  have hp : 0 < d := by linarith
  apply (Real.log_le_log_iff hT (by positivity : 0 < d^k1*(d+1)^R)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith

theorem first_nullity_rank_gap {d T J : ℝ} (R nu k1 k : ℕ)
    (hd : 2≤d) (hT : 0<T) (hJ : 1≤J) (hR : k≤R)
    (hgap : (nu:ℝ)-(k1:ℝ) ≤ (R:ℝ)-k)
    (hbound : Real.log T ≤ (nu:ℝ)*Real.log d+(R:ℝ)*Real.log (d+1)
        - B d*((R:ℝ)-k)-Real.log J) :
    T ≤ d^k1*(d+1)^R := by
  apply first_nullity_certificate R nu k1 k hd hT hbound
  have hdlog : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hR' : 0 ≤ (R:ℝ)-k := by exact sub_nonneg.mpr (by exact_mod_cast hR)
  have h1 := mul_le_mul_of_nonneg_right hgap hdlog
  have h2 := mul_le_mul_of_nonneg_right (logd_lt_B hd).le hR'
  have h3 := Real.log_nonneg hJ
  nlinarith

#print axioms logd_lt_B
#print axioms tangent_nonzero
#print axioms tangent_zero
#print axioms schur_transfer
#print axioms first_nullity_certificate
#print axioms first_nullity_rank_gap
end Cycle18.SchurPenalty
