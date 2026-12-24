import OAThreeModClosure
import OAK2Transfer
/-! All even orders, including the critical four-coordinate case. The
geometric combinatorial certificate is independent of the modulus. -/
noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity OAThreeMod Finset
namespace OAThreeComplete
universe u
variable {α : Type u} {k : ℕ}

theorem good_cuts [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (hk : 2 ≤ k) (D : ProjectionInjective T) : HasGoodCuts T := by
  classical
  intro R cap
  by_cases ht : 3 ≤ k
  · exact OAThree.exists_good_cut ht D R cap
  · have hk2 : k = 2 := by omega
    subst k
    exact OAK2Transfer.exists_good_cut_two D R cap

/-- Full three-error rank rigidity for partial arrays of every order 2k≥4.
All witnesses refer to the same A,B,E and integer grid; no independent
flattening errors are available. -/
theorem minimum_exact_partial [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (hk : 2 ≤ k) (D : ProjectionInjective T) {m d Q : ℤ}
    (hm : 2 ≤ m) (hd : d ≠ 0) (he : m ∣ d) (hq : m*d^2 ∣ Q) :
    (∃ A, AdmissibleThree T d Q A ∧ CPAtMost A (Fintype.card (Code T))) ∧
    ∀ A, AdmissibleThree T d Q A → ∀ r, CPAtMost A r → Fintype.card (Code T) ≤ r :=
  minimum_exact_partial_of_geom D (good_cuts hk D) hm hd he hq

/-- Base m need not be prime. This is an exact ordinary complex CP minimum,
not a claim that every admissible tensor has exactly this rank. -/
theorem minimum_exact_power [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (hk : 2 ≤ k) (H : IsFullOA T) {m : ℤ} (hm : 2 ≤ m) {b q : ℕ} (hb : 1 ≤ b) (hbq : 2*b < q) :
    (∃ A, AdmissibleThree T (m^b) (m^q) A ∧ CPAtMost A (Fintype.card α ^ k)) ∧
    ∀ A, AdmissibleThree T (m^b) (m^q) A → ∀ r, CPAtMost A r → Fintype.card α ^ k ≤ r := by
  rw [← card_code T H]
  apply minimum_exact_partial hk (determines H) hm
  · exact pow_ne_zero _ (by omega)
  · simpa using pow_dvd_pow m hb
  · simpa [pow_mul,pow_succ,mul_comm] using pow_dvd_pow m (show b*2+1 ≤ q by omega)

end OAThreeComplete
#print axioms OAThreeComplete.good_cuts
#print axioms OAThreeComplete.minimum_exact_partial
#print axioms OAThreeComplete.minimum_exact_power
