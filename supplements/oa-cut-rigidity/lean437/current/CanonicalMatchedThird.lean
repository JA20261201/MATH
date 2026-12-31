import CanonicalThirdObstruction
import MatchedPrimeGap

noncomputable section
open OAGeneralCuts OAGeneralRigidity OACanonicalCover
namespace OACanonicalThirdObstruction
set_option maxRecDepth 80000
set_option maxHeartbeats 1500000

/-- Consumer-facing canonical statement: at any integer grid q≥2 a
three-rank drop cannot cost less than four, in the unscaled original model.
The auxiliary prime and the two cut graph spaces are not hypotheses. -/
theorem matched_third_cost (q : ℕ) (hq : 2 ≤ q)
    (Z B : W → ℤ) (V E : Tensor 2 (Fin 3))
    (grid : ∀ w, (Z w:ℂ) = (q:ℂ)*V w)
    (model : ∀ w, V w = indicator TC w + (q:ℂ)*(B w:ℂ) + E w)
    (cp : CPAtMost V 6) : (4:ℝ) ≤ (q:ℝ)^2 * (∑ w, Complex.normSq (E w)) := by
  obtain ⟨p, hp, hdvd, gap⟩ := matched_prime_gap q hq
  let _ : Fact p.Prime := hp
  by_contra! low
  exact no_six_from_grid q hq q (by omega) p hdvd hdvd (by simpa using gap)
    Z B V E (by simpa only [Int.cast_natCast] using grid) model (by simpa only [Int.cast_natCast] using low) cp
/-- Mixed-precision form with the usual integer valuation hypotheses.
No primeness condition on d or Q and no prior divisibility assumptions. -/
theorem valuation_third_cost (p d q : ℕ) [Fact p.Prime]
    (hd : 0 < d) (hq : 2 ≤ q) (hv : 0 < multiplicity p d)
    (hg : multiplicity p d < 2 * multiplicity p q)
    (Z B : W → ℤ) (V E : Tensor 2 (Fin 3))
    (grid : ∀ w, (Z w:ℂ) = (d:ℂ)*V w)
    (model : ∀ w, V w = indicator TC w + (q:ℂ)*(B w:ℂ) + E w)
    (cp : CPAtMost V 6) : (4:ℝ) ≤ (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) := by
  obtain ⟨hpd,hpq,gap⟩ := valuation_gap_certificate p d q hd (by omega) hv hg
  by_contra! low
  exact no_six_from_grid q hq d (by exact_mod_cast hd) p hpd hpq (by simpa using gap)
    Z B V E (by simpa only [Int.cast_natCast] using grid) model (by simpa only [Int.cast_natCast] using low) cp

#print axioms matched_third_cost
#print axioms valuation_third_cost
end OACanonicalThirdObstruction
