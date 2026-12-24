import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace YeoBernoulliKL
open Real

noncomputable def kl (p u : ℝ) : ℝ :=
  p * (log p - log u) + (1-p) * (log (1-p) - log (1-u))

theorem kl_eq_ratio (p u : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hu : 0 < u) (hu1 : u < 1) :
    kl p u = p * log (p/u) + (1-p) * log ((1-p)/(1-u)) := by
  unfold kl
  rw [log_div hp.ne' hu.ne', log_div (by linarith : 1-p ≠ 0) (by linarith : 1-u ≠ 0)]

/-- The tangent lower bound for a logarithmic ratio. -/
private theorem log_ratio_lower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 - b/a ≤ log a - log b := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  linarith

theorem kl_nonneg (p u : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hu : 0 < u) (hu1 : u < 1) : 0 ≤ kl p u := by
  have h1 := mul_le_mul_of_nonneg_left (log_ratio_lower p u hp hu) hp.le
  have h2 := mul_le_mul_of_nonneg_left
    (log_ratio_lower (1-p) (1-u) (by linarith) (by linarith)) (by linarith : 0 ≤ 1-p)
  have h3 : p * (1 - u / p) = p - u := by field_simp
  have h4 : (1-p) * (1-(1-u)/(1-p)) = u-p := by field_simp [(by linarith : 1-p ≠ 0)]; ring
  rw [h3] at h1
  rw [h4] at h2
  unfold kl
  linarith

/-- For fixed p, KL(p||u) increases when u increases on [p,1). -/
theorem kl_mono_right (p u v : ℝ) (hp : 0 < p) (hpu : p ≤ u)
    (huv : u ≤ v) (hv : v < 1) : kl p u ≤ kl p v := by
  have hu : 0 < u := hp.trans_le hpu
  have hu1 : u < 1 := huv.trans_lt hv
  have hv0 : 0 < v := hu.trans_le huv
  have hp1 : p < 1 := hpu.trans_lt hu1
  have h1 := mul_le_mul_of_nonneg_left (log_ratio_lower u v hu hv0) hp.le
  have h2 := mul_le_mul_of_nonneg_left
    (log_ratio_lower (1-u) (1-v) (by linarith) (by linarith)) (by linarith : 0 ≤ 1-p)
  have h3 : 0 ≤ p * (1-v/u) + (1-p) * (1-(1-v)/(1-u)) := by
    have hden : 0 < u*(1-u) := mul_pos hu (by linarith)
    apply nonneg_of_mul_nonneg_left _ hden
    have he : (p*(1-v/u)+(1-p)*(1-(1-v)/(1-u)))*(u*(1-u)) = (v-u)*(u-p) := by
      field_simp [hu.ne', (by linarith : 1-u ≠ 0)]
      ring
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hpu)
  unfold kl
  linarith

/-- For fixed u, KL(p||u) decreases when p increases on (0,u]. -/
theorem kl_antitone_left (p q u : ℝ) (hp : 0 < p) (hpq : p ≤ q)
    (hqu : q ≤ u) (hu1 : u < 1) : kl q u ≤ kl p u := by
  have hq : 0 < q := hp.trans_le hpq
  have hu : 0 < u := hq.trans_le hqu
  have hq1 : q < 1 := hqu.trans_lt hu1
  have hp1 : p < 1 := hpq.trans_lt hq1
  have hn := kl_nonneg p q hp hp1 hq hq1
  have hl : log q ≤ log u := log_le_log hq hqu
  have hr : log (1-u) ≤ log (1-q) := log_le_log (by linarith) (by linarith)
  have he : kl p u - kl q u = kl p q + (q-p)*(log u - log q + (log (1-q)-log (1-u))) := by
    unfold kl
    ring
  have ht := mul_nonneg (sub_nonneg.mpr hpq) (by linarith : 0 ≤ log u - log q + (log (1-q)-log (1-u)))
  linarith

#print axioms kl_eq_ratio
#print axioms kl_nonneg
#print axioms kl_mono_right
#print axioms kl_antitone_left
end YeoBernoulliKL
