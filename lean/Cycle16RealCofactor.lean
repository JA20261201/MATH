import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import Cycle16CriticalCofactor

/-! Direct real-valued, unscaled input and ordinary projective ratios. -/
namespace Cycle16.CriticalCofactor.RealBridge
open Cycle16.CriticalCofactor

private theorem mag_eq_abs (x : ℝ) : mag x = |x| := by
  by_cases h : x < 0
  · simp [mag,h,abs_of_neg h]
  · simp [mag,h,abs_of_nonneg (le_of_not_gt h)]

private def scl (s : ℝ) (v : Vec ℝ) : Vec ℝ := ⟨s*v.x,s*v.y,s*v.z⟩
private theorem dot_scl (a v : Vec ℝ) (s : ℝ) :
    dot a (scl s v) = s*dot a v := by simp only [dot,scl]; ring
private theorem scaled_abs (a v : Vec ℝ) {t : ℝ} (ht : 0 < t) :
    mag (dot a (scl (t^3) v)) = t^3*|dot a v| := by
  rw [dot_scl,mag_eq_abs,abs_mul,abs_of_pos (pow_pos ht 3)]

/-- The source hypotheses in the original (unscaled) coordinates, with the
components reindexed so the non-small input coordinate is the first one. -/
theorem real_offdiagonal_minor_vanish {a b c : Vec Int} {u : Vec ℝ} {t H E : ℝ}
    (ht : 0<t) (hlarge : 18*H*H*E<t)
    (ha : sides (liftZ a) (H*t)) (hb : sides (liftZ b) (H*t))
    (hc : sides (liftZ c) (H*t))
    (hA : t^3*|dot (liftZ a) u|≤E) (hB : t^3*|dot (liftZ b) u|≤E)
    (hC : t^3*|dot (liftZ c) u|≤E) (hu : 1≤3*|u.x|) : det a b c = 0 := by
  apply offdiagonal_minor_vanish (u := scl (t^3) u) ht hlarge ha hb hc
  · rwa [scaled_abs _ _ ht]
  · rwa [scaled_abs _ _ ht]
  · rwa [scaled_abs _ _ ht]
  · simp only [scl,mag_eq_abs,abs_mul,abs_of_pos (pow_pos ht 3)]
    nlinarith [mul_le_mul_of_nonneg_left hu (le_of_lt (pow_pos ht 3))]

private theorem projective {p q x y t k : ℝ} (ht : 0<t) (hp : p≠0) (hx : x≠0)
    (h : t^4*|p*y-q*x| ≤ k*(|p| * |x|)) :
    |y/x-q/p| ≤ k/t^4 := by
  have hh : y/x-q/p = (p*y-q*x)/(p*x) := by field_simp
  rw [hh,abs_div,abs_mul,le_div_iff₀ (pow_pos ht 4)]
  have hπ : 0 < |p| * |x| := mul_pos (abs_pos.mpr hp) (abs_pos.mpr hx)
  rwa [div_mul_eq_mul_div,div_le_iff₀ hπ,mul_comm |p*y-q*x|] 

theorem real_critical_pivot {a b c : Vec Int} {u : Vec ℝ} {t H E M : ℝ}
    (ht : 0<t) (hH : 0≤H) (hE : 0≤E) (hM : 0≤M)
    (ha : sides (liftZ a) (H*t)) (hb : sides (liftZ b) (H*t))
    (hc : sides (liftZ c) (H*t))
    (hA : t^3*|dot (liftZ a) u|≤E) (hB : t^3*|dot (liftZ b) u|≤E)
    (hC : t^2*|dot (liftZ c) u|≤M) (hu : 1≤3*|u.x|)
    (hdet : det a b c≠0) (hlarge : 24*H*H*E≤t) :
    let w := cross (liftZ (K:=ℝ) a) (liftZ b)
    t^2 ≤ 6*M*|w.x| ∧ |w.x| ≤ 2*H^2*t^2 ∧
    2*|((det a b c : Int) : ℝ)| ≤ 12*M*H^2+1 ∧
    |u.y/u.x-w.y/w.x| ≤ 36*H*E*M/t^4 ∧
    |u.z/u.x-w.z/w.x| ≤ 36*H*E*M/t^4 := by
  let v := scl (t^3) u
  let w := cross (liftZ (K:=ℝ) a) (liftZ b)
  have ht3 := pow_pos ht 3
  have cv : mag (dot (liftZ c) v) ≤ M*t := by
    rw [show v = _ from rfl, scaled_abs _ _ ht]
    nlinarith [mul_le_mul_of_nonneg_left hC ht.le]
  have uv : t*t*t ≤ 3*mag v.x := by
    simp only [v,scl,mag_eq_abs,abs_mul,abs_of_pos ht3]
    nlinarith [mul_le_mul_of_nonneg_left hu ht3.le]
  obtain ⟨l,h,d,y,z⟩ := critical_integer_pivot (u:=v) ht hH hE hM ha hb hc
    ((scaled_abs _ _ ht).symm ▸ hA) ((scaled_abs _ _ ht).symm ▸ hB)
    cv uv hdet hlarge
  change t*t ≤ 6*M*mag w.x at l
  change mag w.x ≤ _ at h
  change t^4 * mag (w.x*v.y-w.y*v.x) ≤ _ at y
  change t^4 * mag (w.x*v.z-w.z*v.x) ≤ _ at z
  simp only [mag_eq_abs] at l h d y z
  have wx : w.x ≠ 0 := by intro e; rw [e,abs_zero,mul_zero] at l; nlinarith [sq_pos_of_pos ht]
  have vx : v.x ≠ 0 := by
    intro e; rw [e,mag_eq_abs,abs_zero,mul_zero] at uv
    nlinarith [ht3]
  have ux : u.x ≠ 0 := by intro e; rw [e,abs_zero,mul_zero] at hu; norm_num at hu
  have vy : v.y/v.x = u.y/u.x := by change (t^3*u.y)/(t^3*u.x)=_; field_simp
  have vz : v.z/v.x = u.z/u.x := by change (t^3*u.z)/(t^3*u.x)=_; field_simp
  exact ⟨by nlinarith only [l],by nlinarith only [h],by nlinarith only [d],
    vy ▸ projective ht wx vx y, vz ▸ projective ht wx vx z⟩
end Cycle16.CriticalCofactor.RealBridge

#print axioms Cycle16.CriticalCofactor.RealBridge.real_offdiagonal_minor_vanish
#print axioms Cycle16.CriticalCofactor.RealBridge.real_critical_pivot

