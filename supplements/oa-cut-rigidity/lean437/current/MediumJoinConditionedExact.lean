import MediumJoinExact
import MediumJoinConditioned

/-! At intermediate precision the conditioned-cut method puts every fixed
short-center marker on the same side. A cut avoiding all long joins then
certifies exact energy and eliminates all off-code residuals at equality. -/
noncomputable section
open OAGeneralCuts OAGeneralRigidity
namespace LongWalkSpectrum
universe u
variable {α : Type u} {k : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem optimal_energy_off_zero_medium_conditioned [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(2*b+1) ∣ d*Q) (hm : 2*d ≤ p^(b+1))
    (j : ℕ) (hj : j ≤ Fintype.card (Code T))
    (hjk : j*d.natAbs^2 ≤ k)
    (hbudget : 2^(2*k-(k/2+2))*(j*d.natAbs^2)*(j*d.natAbs^2-1) <
      (2*k-j*d.natAbs^2).choose (k-j*d.natAbs^2))
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (hcp : CPAtMost V (Fintype.card (Code T)-j))
    (hsmall : OAEnergy.energy R ≤ j*d.natAbs^2) :
    OAEnergy.energy R = j*d.natAbs^2 ∧
      (HighDistanceSpectrum.offResidual T R).card = 0 := by
  classical
  let F := HighDistanceSpectrum.offResidual T R
  let a := (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card
  have he := HighDistanceSpectrum.count_energy (T:=T) R hd hm
  change d.natAbs^2*a+F.card ≤ OAEnergy.energy R at he
  have hF : F.card ≤ j*d.natAbs^2 := by omega
  obtain ⟨I,hI,hzero⟩ := exists_zero_medium_charge_conditioned D F hk _ hF hjk hbudget
  have hr := lower_medium_pruned_cut D b hd hp hp2 hW B R V hV _ hcp I hI
  have hr' : Fintype.card (Code T) ≤ Fintype.card (Code T)-j+a+mediumCharge F T I := by
    simpa [F,a,mediumCharge,splitCenterWords,Nat.add_assoc] using hr
  have hja : j ≤ a := by omega
  have hlow : j*d.natAbs^2 ≤ d.natAbs^2*a := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (d.natAbs^2) hja
  change OAEnergy.energy R = j*d.natAbs^2 ∧ F.card=0
  omega

theorem exact_spectrum_medium_conditioned [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(2*b+1) ∣ d*Q) (hm : 2*d ≤ p^(b+1))
    (j : ℕ) (hj : j ≤ Fintype.card (Code T))
    (hjk : j*d.natAbs^2 ≤ k)
    (hbudget : 2^(2*k-(k/2+2))*(j*d.natAbs^2)*(j*d.natAbs^2-1) <
      (2*k-j*d.natAbs^2).choose (k-j*d.natAbs^2)) :
    ListShadowSpectrum.ExactSpectrum T d Q j := by
  classical
  refine ⟨HighDistanceWitness.deletion_witness d Q j hj,?_⟩
  intro V B R hv hc
  by_contra! he
  have h := optimal_energy_off_zero_medium_conditioned D hk b hd hp hp2 hW hm
    j hj hjk hbudget B R V hv hc (by omega)
  omega

/-- Slightly weaker strict-cost test: it suffices to condition at energy
j*d²-1 when only exact optimal energy, rather than equality-case support,
is sought. -/
theorem exact_spectrum_medium_conditioned_strict [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(2*b+1) ∣ d*Q) (hm : 2*d ≤ p^(b+1))
    (j : ℕ) (hj : j ≤ Fintype.card (Code T))
    (hjk : j*d.natAbs^2-1 ≤ k)
    (hbudget : 2^(2*k-(k/2+2))*(j*d.natAbs^2-1)*(j*d.natAbs^2-2) <
      (2*k-(j*d.natAbs^2-1)).choose (k-(j*d.natAbs^2-1))) :
    ListShadowSpectrum.ExactSpectrum T d Q j := by
  classical
  refine ⟨HighDistanceWitness.deletion_witness d Q j hj,?_⟩
  intro V B R hv hc
  by_contra! hsmall
  let F := HighDistanceSpectrum.offResidual T R
  let a := (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card
  have he := HighDistanceSpectrum.count_energy (T:=T) R hd hm
  change d.natAbs^2*a+F.card ≤ OAEnergy.energy R at he
  have hF : F.card ≤ j*d.natAbs^2-1 := by omega
  have hbudget' : 2^(2*k-(k/2+2))*(j*d.natAbs^2-1)*(j*d.natAbs^2-1-1) <
      (2*k-(j*d.natAbs^2-1)).choose (k-(j*d.natAbs^2-1)) := by
    rw [show j*d.natAbs^2-1-1 = j*d.natAbs^2-2 by omega]
    exact hbudget
  obtain ⟨I,hI,hzero⟩ := exists_zero_medium_charge_conditioned D F hk _ hF hjk hbudget'
  have hr := lower_medium_pruned_cut D b hd hp hp2 hW B R V hv _ hc I hI
  have hr' : Fintype.card (Code T) ≤ Fintype.card (Code T)-j+a+mediumCharge F T I := by
    simpa [F,a,mediumCharge,splitCenterWords,Nat.add_assoc] using hr
  have hja : j ≤ a := by omega
  have hlow : j*d.natAbs^2 ≤ d.natAbs^2*a := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (d.natAbs^2) hja
  omega

end LongWalkSpectrum
#print axioms LongWalkSpectrum.optimal_energy_off_zero_medium_conditioned
#print axioms LongWalkSpectrum.exact_spectrum_medium_conditioned

#print axioms LongWalkSpectrum.exact_spectrum_medium_conditioned_strict
