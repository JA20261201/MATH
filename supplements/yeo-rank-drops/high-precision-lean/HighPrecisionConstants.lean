import Mathlib.Tactic.NormNum

namespace HighPrecisionConstants
set_option exponentiation.threshold 512
-- Exact integer certificates for the logarithmic comparisons in the written proof.
theorem alpha4_cert : 5^6 < (4:ℕ)^7 := by decide
theorem alpha8_cert : 9^17 < (8:ℕ)^18 := by decide
theorem normal4_cert : 41^72 < (2:ℕ)^386 := by decide
theorem normal8_cert : 73^9 < (2:ℕ)^57 := by decide
theorem q25_filter (e p u w : ℕ) (he : e ≤ 38) (hp : 4 ≤ p)
    (h1 : 6*27+6*p ≤ 6*e+(p-4))
    (h2 : 6*25 ≤ 6*u+(p-4)) (hw : 14 ≤ w) (hew : e=u+w) :
    p≤12 ∧ e=38 ∧ u=24 ∧ w=14 := by omega
#print axioms alpha4_cert
#print axioms alpha8_cert
#print axioms normal4_cert
#print axioms normal8_cert
#print axioms q25_filter
end HighPrecisionConstants
