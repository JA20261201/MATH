import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Cycle15GcdChords

/-! Actual real logarithm interface for the earlier integer secant result,
and the tangent inequalities consumed by the QR proof. -/
namespace Cycle16.RealLog

open Cycle15.GcdChords

theorem modAt_pos (N d p : Nat) (hN : 0 < N) : 0 < modAt N d p := by
  unfold modAt Cycle15.GcdChords.residual
  have hg := Nat.gcd_pos_of_pos_left (d ^ p) hN
  exact Nat.div_pos (Nat.gcd_le_left (d ^ p) hN) hg

theorem actual_log_secant (N d a r s : Nat) (hN : 0 < N) :
    ((r+s : Nat) : ℝ) * Real.log (modAt N d (a+r) : ℝ) ≤
      (s:ℝ) * Real.log (modAt N d a : ℝ) +
      (r:ℝ) * Real.log (modAt N d (a+r+s) : ℝ) := by
  have ha : 0 < (modAt N d a : ℝ) := by exact_mod_cast modAt_pos N d a hN
  have hb : 0 < (modAt N d (a+r) : ℝ) := by exact_mod_cast modAt_pos N d (a+r) hN
  have hc : 0 < (modAt N d (a+r+s) : ℝ) := by exact_mod_cast modAt_pos N d (a+r+s) hN
  have hdiv := natural_secant N d a r s hN
  have hp : 0 < modAt N d a ^ s * modAt N d (a+r+s)^r := Nat.mul_pos (Nat.pow_pos (modAt_pos N d a hN)) (Nat.pow_pos (modAt_pos N d (a+r+s) hN))
  have hle : (modAt N d (a+r) : ℝ)^(r+s) ≤ (modAt N d a : ℝ)^s * (modAt N d (a+r+s) : ℝ)^r := by
    exact_mod_cast Nat.le_of_dvd hp hdiv
  have hlog := Real.log_le_log (pow_pos hb _) hle
  rw [Real.log_mul (ne_of_gt (pow_pos ha _)) (ne_of_gt (pow_pos hc _)), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  exact hlog

theorem tangent_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x ≤ Real.log y - 1 + x / y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith

theorem log_mul_tangent {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x-1 := Real.log_le_sub_one_of_pos hx

theorem squared_energy_tangent {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    Real.log (d + Real.sqrt x) ≤ Real.log (d+1) + (x-1)/(2*(d+1)) := by
  have hs := Real.sq_sqrt hx
  have hs0 := Real.sqrt_nonneg x
  have hbase : 0 < d+1 := by linarith
  have hnum : 0 < d+Real.sqrt x := by positivity
  have ht := tangent_log hnum hbase
  have hsq := sq_nonneg (Real.sqrt x - 1)
  have hlin : 2 * Real.sqrt x ≤ x+1 := by nlinarith
  have hfrac : (d+Real.sqrt x)/(d+1) - 1 ≤ (x-1)/(2*(d+1)) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(d+1))).2
    field_simp
    nlinarith
  linarith

theorem zero_column_energy_tangent {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    Real.log (Real.sqrt (d^2+x)) ≤ Real.log d + x/(2*d^2) := by
  have hbase : 0 < d^2 := by positivity
  have hnum : 0 < d^2+x := by positivity
  have ht := tangent_log hnum hbase
  rw [Real.log_sqrt (le_of_lt hnum)]
  rw [Real.log_pow] at ht
  have hd2 : (d^2+x)/d^2 - 1 = x/d^2 := by field_simp; ring
  have hfrac : x/d^2/2 = x/(2*d^2) := by ring
  rw [hfrac.symm]
  linarith


/-- The scalar envelope for a finite nonzero-eigenvalue group with
mean square-column energy at least one. No per-column energy lower bound. -/
theorem nonzero_group_budget {d : ℝ} (hd : 2 ≤ d) {ι : Type} (I : Finset ι)
    (e : ι → ℝ) (he : ∀ i ∈ I, 0 ≤ e i)
    (hmean : (I.card : ℝ) ≤ ∑ i ∈ I, e i) :
    ∑ i ∈ I, Real.log (d + Real.sqrt (e i)) ≤
      Real.log (d+1) * ∑ i ∈ I, e i := by
  have hdpos : 0 < d := by linarith
  have hbase : 0 < d+1 := by linarith
  have ht := tangent_log (x := 1) (y := d+1) (by norm_num) hbase
  rw [Real.log_one] at ht
  have hsmall : 1/(2*(d+1)) ≤ Real.log (d+1) := by
    have haux : 1/(2*(d+1)) ≤ 1-1/(d+1) := by
      have hineq : 1 / (d+1) ≤ 1/3 := by
        apply (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) hbase (by norm_num : (0:ℝ)<3)).2
        linarith
      have heq : 1/(2*(d+1)) = (1/(d+1))/2 := by field_simp
      rw [heq]
      linarith
    linarith
  calc
    ∑ i ∈ I, Real.log (d+Real.sqrt (e i)) ≤
      ∑ i ∈ I, (Real.log (d+1)+(e i-1)/(2*(d+1))) :=
        Finset.sum_le_sum fun i hi => squared_energy_tangent hdpos (he i hi)
    _ = (I.card : ℝ)*Real.log (d+1)+((∑ i ∈ I,e i)-(I.card:ℝ))/(2*(d+1)) := by
        simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      have hdiff : 0 ≤ (∑ i ∈ I,e i)-(I.card:ℝ) := sub_nonneg.mpr hmean
      have hm := mul_le_mul_of_nonneg_left hsmall hdiff
      simp only [div_eq_mul_inv, one_mul] at hm ⊢
      nlinarith

/-- Turns the finite torsion cardinality and determinantal-divisor bounds
into the actual logarithmic lower bound used by a one-minor QR argument. -/
theorem cardinal_minor_log (N d p H T Δ : Nat) (hN : 0 < N)
    (hcard : modAt N d p ^ H ≤ T) (hminor : T ∣ Δ) (hΔ : 0 < Δ) :
    (H : ℝ) * Real.log (modAt N d p : ℝ) ≤ Real.log (Δ : ℝ) := by
  have hq : 0 < (modAt N d p : ℝ) := by exact_mod_cast modAt_pos N d p hN
  have hle : (modAt N d p : ℝ)^H ≤ (Δ : ℝ) := by
    exact_mod_cast le_trans hcard (Nat.le_of_dvd hΔ hminor)
  have hl := Real.log_le_log (pow_pos hq H) hle
  rwa [Real.log_pow] at hl

#print axioms cardinal_minor_log
#print axioms nonzero_group_budget
#print axioms modAt_pos
#print axioms actual_log_secant
#print axioms tangent_log
#print axioms log_mul_tangent
#print axioms squared_energy_tangent
#print axioms zero_column_energy_tangent
end Cycle16.RealLog
