import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic

namespace OACanonicalThirdObstruction

/-- No prime or p-adic assumptions need to be supplied at matched q=d. -/
theorem matched_prime_gap (q : ℕ) (hq : 2 ≤ q) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, (p:ℤ) ∣ (q:ℤ) ∧
      (padicNorm p (q:ℚ))^2 < padicNorm p (q:ℚ) := by
  let p := q.minFac
  let _hp : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have hD : p ∣ q := Nat.minFac_dvd q
  have hL := (padicNorm.nat_lt_one_iff (p:=p) q).mpr hD
  have h0 : (0:ℚ) < padicNorm p (q:ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (fun he => (by exact_mod_cast (by omega : q ≠ 0) : (q:ℚ) ≠ 0)
      (padicNorm.zero_of_padicNorm_eq_zero he.symm))
  exact ⟨p,inferInstance,by exact_mod_cast hD, by
    nlinarith [mul_pos h0 (sub_pos.mpr hL)]⟩

/-- A valuation certificate in the original paper's notation converts to all
three arithmetic premises without requiring q or d to be prime powers. -/
theorem valuation_gap_certificate (p d q : ℕ) [Fact p.Prime]
    (hd : 0 < d) (hq : 0 < q) (hv : 0 < multiplicity p d)
    (hg : multiplicity p d < 2 * multiplicity p q) :
    (p:ℤ) ∣ (d:ℤ) ∧ (p:ℤ) ∣ (q:ℤ) ∧
      (padicNorm p (q:ℚ))^2 < padicNorm p (d:ℚ) := by
  have eq0 : (q:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hq
  have ed0 : (d:ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd
  refine ⟨by exact_mod_cast dvd_of_multiplicity_pos hv,
    by exact_mod_cast (dvd_of_multiplicity_pos (show 0 < multiplicity p q by omega)), ?_⟩
  rw [pow_two, ← padicNorm.mul, padicNorm.eq_zpow_of_ne_zero (mul_ne_zero eq0 eq0),
    padicNorm.eq_zpow_of_ne_zero ed0]
  apply zpow_lt_zpow_right₀ (show (1:ℚ) < p by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)
  rw [padicValRat.mul eq0 eq0]
  simp only [padicValRat.of_nat]
  omega

#print axioms valuation_gap_certificate
#print axioms matched_prime_gap
end OACanonicalThirdObstruction
