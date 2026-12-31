import CanonicalReverse
import Mathlib.NumberTheory.Padics.PadicNorm

noncomputable section
open OAGeneralCuts OAGeneralRigidity OA9Third OACanonicalCover
namespace OAActualReverse
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem certificate_reverse_signed
    {d m : ℤ} (q : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m) (hd : d ≠ 0)
    (hmd : m ∣ d) (hmq : m ∣ (q:ℤ)) (B R : W → ℤ) (V : Tensor 2 (Fin 3))
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator TC w +
        (R w:ℂ) + ((d*(q:ℤ):ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3)
    (S : List (Fin 81)) (hS : ∀ r ∈ S, R (decode r) ≠ 0) (u : ℕ)
    (rev : isReverseWith boundedSpec (S.map Fin.val) u = true) :
    ∃ r ∈ S, (q:ℤ)^2 ∣ d - R (decode r) * (q:ℤ) * B (decode u) := by
  classical
  obtain ⟨h,r,hr,hu⟩ := canonical_reverse_exists S u rev
  have hn : Fintype.card (Code TC) = 9 := by rw [card_code TC code_full]; decide
  have h0 := hS r hr
  rw [← edge_mix h r] at h0
  have hv := actual_reverse_cut (determines code_full) (cut h) hn q hq hm hd
    hmd hmq B R V model cp low (left h r) (right h r) h0
  change (q:ℤ)^2 ∣ d - R (mix _ _ _ _) * (q:ℤ) * B (mix _ _ _ _) at hv
  rw [edge_mix,← hu] at hv
  exact ⟨r,hr,hv⟩

/-- For any integer multiple error, the reverse congruence forces the reverse
lift strictly above the Q-norm as soon as the d-norm exceeds the Q-squared
norm. The same strict gap survives a Q-small change to the actual graph
coefficient. This also covers nonmatched/composite grids. -/
theorem norm_gap_of_reverse_divisibility (p : ℕ) [Fact p.Prime] (q d s b : ℤ)
    (hdiv : q^2 ∣ d - s*q*b)
    (gap : padicNorm p (q:ℚ)^2 < padicNorm p (d:ℚ))
    (x : ℚ) (close : padicNorm p (x-(b:ℚ)) ≤ padicNorm p (q:ℚ)) :
    padicNorm p (q:ℚ) < padicNorm p x := by
  obtain ⟨t,ht⟩ := hdiv
  have e : (d:ℚ) = (s:ℚ)*q*b + (q:ℚ)^2*t := by
    exact_mod_cast (show d = s*q*b + q^2*t by linarith)
  by_contra! bad
  have bound : padicNorm p (b:ℚ) ≤ padicNorm p (q:ℚ) := by
    calc
      _ = padicNorm p (x - (x-(b:ℚ))) := by congr 1; ring
      _ ≤ _ := padicNorm.sub
      _ ≤ _ := max_le bad close
  have pos := padicNorm.nonneg (p:=p) (q:ℚ)
  have pos2 := sq_nonneg (padicNorm p (q:ℚ))
  apply (not_le_of_gt gap)
  rw [e]
  apply le_trans padicNorm.nonarchimedean
  apply max_le
  · rw [padicNorm.mul,padicNorm.mul,pow_two]
    exact mul_le_mul
      (le_trans (mul_le_mul_of_nonneg_right (padicNorm.of_int (p:=p) s) pos)
        (by rw [one_mul])) bound (padicNorm.nonneg _) pos
  · rw [padicNorm.mul, pow_two, padicNorm.mul, ← pow_two]
    exact (mul_le_mul_of_nonneg_left (padicNorm.of_int (p:=p) t) pos2).trans (by simp)

theorem certificate_reverse_norm_gap
    {d m : ℤ} (q : ℕ) (hq : 2 ≤ q) (hm : 2 ≤ m) (hd : d ≠ 0)
    (hmd : m ∣ d) (hmq : m ∣ (q:ℤ)) (B R : W → ℤ) (V : Tensor 2 (Fin 3))
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator TC w +
        (R w:ℂ) + ((d*(q:ℤ):ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3)
    (S : List (Fin 81)) (hS : ∀ r ∈ S, R (decode r) ≠ 0) (u : ℕ)
    (rev : isReverseWith boundedSpec (S.map Fin.val) u = true)
    (p : ℕ) [Fact p.Prime] (gap : (padicNorm p (q:ℚ))^2 < padicNorm p (d:ℚ))
    (x : ℚ) (close : padicNorm p (x-(B (decode u):ℚ)) ≤ padicNorm p (q:ℚ)) :
    padicNorm p (q:ℚ) < padicNorm p x := by
  obtain ⟨r,_,hr⟩ := certificate_reverse_signed q hq hm hd hmd hmq B R V model cp low S hS u rev
  exact norm_gap_of_reverse_divisibility p q d _ _ hr (by simpa using gap) x (by simpa using close)

#print axioms certificate_reverse_signed
#print axioms norm_gap_of_reverse_divisibility
#print axioms certificate_reverse_norm_gap
end OAActualReverse
