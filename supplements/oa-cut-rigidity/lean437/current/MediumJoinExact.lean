import MediumJoinPrune
import MediumJoinAverage
import MediumJoinEnergy

/-! End-to-end ordinary-complex CP lower bound at the intermediate precision,
using a *single* cut for the actual long joins and short-center marker charges. -/
noncomputable section
open OAGeneralCuts OAGeneralRigidity
namespace LongWalkSpectrum
universe u
variable {α : Type u} {k : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem lower_medium_pruned_average [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(2*b+1) ∣ d*Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (r : ℕ) (hcp : CPAtMost V r) :
    ∃ l : ℕ, Fintype.card (Code T) ≤ r +
      (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card + l ∧
      (2*k).choose k * l ≤
        2^(2*k-(k/2+2)) * (HighDistanceSpectrum.offResidual T R).card *
        ((HighDistanceSpectrum.offResidual T R).card-1) +
        (2*k-2).choose (k-1) * (HighDistanceSpectrum.offResidual T R).card := by
  classical
  let F := HighDistanceSpectrum.offResidual T R
  obtain ⟨I,hI,hcount⟩ := exists_bounded_medium_charge D F hk
  refine ⟨mediumCharge F T I,?_,hcount⟩
  simpa [mediumCharge,splitCenterWords,F,Nat.add_assoc] using
    lower_medium_pruned_cut D b hd hp hp2 hW B R V hV r hcp I hI

/-- True CP optimum (not merely a cut-rank statement) in the explicit
intermediate-precision budget.  The strict inequality on the budget is
at energy j*d² - 1; no assertion on equality-case support is made. -/
theorem exact_spectrum_medium [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(2*b+1) ∣ d*Q) (hm : 2*d ≤ p^(b+1))
    (j : ℕ) (hj : j ≤ Fintype.card (Code T))
    (hbudget : 2^(2*k-(k/2+2))*(j*d.natAbs^2-1)*(j*d.natAbs^2-2) +
      (2*k-2).choose (k-1)*(j*d.natAbs^2-1) < (2*k).choose k*j) :
    ListShadowSpectrum.ExactSpectrum T d Q j := by
  classical
  refine ⟨HighDistanceWitness.deletion_witness d Q j hj,?_⟩
  intro V B R hv hc
  obtain ⟨l,hr,hav⟩ := lower_medium_pruned_average D hk b hd hp hp2 hW B R V hv _ hc
  exact MediumJoinEnergy.energy_lower _ _ j _ _ _ _ l _ _ _ hj le_rfl hr
    (HighDistanceSpectrum.count_energy (T:=T) R hd hm) hav hbudget

end LongWalkSpectrum
#print axioms LongWalkSpectrum.lower_medium_pruned_average
#print axioms LongWalkSpectrum.exact_spectrum_medium
