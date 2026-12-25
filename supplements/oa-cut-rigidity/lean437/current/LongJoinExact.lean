import LongJoinPrune
import LongJoinEnergy

noncomputable section
open OAGeneralCuts OAGeneralRigidity
namespace LongWalkSpectrum
universe u
variable {α : Type u} {k : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Exact spectrum, with absence of every off-support entry at equality, in
the exponential rank-loss range of the averaged long-pair certificate. -/
theorem optimal_energy_off_zero [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(3*b+1) ∣ d*Q) (hm : 2*d ≤ p^(b+1))
    (j : ℕ) (hj : j ≤ Fintype.card (Code T))
    (hbudget : 2^(2*k-longThreshold k)*d.natAbs^2*(j*d.natAbs^2-1) < (2*k).choose k)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (hcp : CPAtMost V (Fintype.card (Code T)-j))
    (hsmall : OAEnergy.energy R ≤ j*d.natAbs^2) :
    OAEnergy.energy R = j*d.natAbs^2 ∧ (HighDistanceSpectrum.offResidual T R).card = 0 := by
  classical
  obtain ⟨l,hr,hav⟩ := lower_pruned_average D hk b hd hp hp2 hW B R V hV _ hcp
  exact LongJoinEnergy.energy_eq_and_off_zero _ _ j _ _ _ _ l _ _ hj le_rfl hr
    (HighDistanceSpectrum.count_energy (T:=T) R hd hm) hav hbudget hsmall

theorem exact_spectrum_averaged [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(3*b+1) ∣ d*Q) (hm : 2*d ≤ p^(b+1))
    (j : ℕ) (hj : j ≤ Fintype.card (Code T))
    (hbudget : 2^(2*k-longThreshold k)*d.natAbs^2*(j*d.natAbs^2-1) < (2*k).choose k) :
    ListShadowSpectrum.ExactSpectrum T d Q j := by
  classical
  refine ⟨HighDistanceWitness.deletion_witness d Q j hj,?_⟩
  intro V B R hv hc
  by_contra! he
  have h := optimal_energy_off_zero D hk b hd hp hp2 hW hm j hj hbudget B R V hv hc (by omega)
  omega

end LongWalkSpectrum
#print axioms LongWalkSpectrum.optimal_energy_off_zero
#print axioms LongWalkSpectrum.exact_spectrum_averaged
