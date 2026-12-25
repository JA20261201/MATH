import HighDistanceSpectrum
import ListShadowIncidence

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity
namespace ListShadowSpectrum
universe u
variable {α : Type u} {k s : ℕ}
local notation "P" => Fin (2*k)
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Actual least integer energy for a prescribed loss of ordinary complex
CP rank: an attainment witness and a universal lower bound. -/
def ExactSpectrum [Fintype α] (T : Word k α → Prop) [Fintype (Code T)]
    (d Q : ℤ) (j : ℕ) : Prop :=
    (∃ (V : Tensor k α) (B R : Word k α → ℤ),
      OAEnergy.energy R = j * d.natAbs^2 ∧
      (∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
        ((d*Q : ℤ) : ℂ) * (B w : ℂ)) ∧
      CPAtMost V (Fintype.card (Code T) - j)) ∧
    (∀ (V : Tensor k α) (B R : Word k α → ℤ),
      (∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
        ((d*Q : ℤ) : ℂ) * (B w : ℂ)) →
      CPAtMost V (Fintype.card (Code T) - j) → j*d.natAbs^2 ≤ OAEnergy.energy R)

/-- Exact spectrum from a verified, uniform upper bound on the actual
off-word cut incidence. All matrix and decomposition semantics are inherited
from the end-to-end exact-spectrum proof. -/
theorem spectrum_of_incidence [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (PI : ProjectionInjective T) (a b : ℕ) (ha : 0 < a)
    (Hinc : ∀ x, ¬T x → a * (survivingCuts T x).card ≤ b)
    {d Q p : ℤ} {e : ℕ}
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^e ∣ d*Q) (hm : 2*d ≤ p^e)
    (hcut : d.natAbs^2 * b ≤ a * (2*k).choose k)
    (j : ℕ) (hj : j ≤ Fintype.card (Code T)) :
    ExactSpectrum T d Q j := by
  classical
  unfold ExactSpectrum
  refine ⟨HighDistanceWitness.deletion_witness d Q j hj, ?_⟩
  intro V B R hv hc
  let C := b/a
  have hab : C*a ≤ b := Nat.div_mul_le_self _ _
  have hcut' : d.natAbs^2 * C ≤ (2*k).choose k := by
    apply Nat.le_of_mul_le_mul_right (c := a) ?_ ha
    calc
      _ = d.natAbs^2 * (C*a) := by ring
      _ ≤ d.natAbs^2 * b := Nat.mul_le_mul_left _ hab
      _ ≤ _ := hcut
      _ = _ := Nat.mul_comm _ _
  have hin (x : Word k α) (hx : ¬T x) : 1 * (survivingCuts T x).card ≤ C := by
    rw [one_mul]
    exact (Nat.le_div_iff_mul_le ha).mpr (by simpa only [Nat.mul_comm] using Hinc x hx)
  obtain ⟨I,hI,hcount⟩ := exists_bounded_cut_code_minor_off_count T PI 1 C hin R
  have hcount' :
      ((Finset.univ : Finset (Code T × Code T)).filter (fun z =>
        z.1 ≠ z.2 ∧ R (mix I true z.1.val z.2.val) ≠ 0)).card ≤
      C * (HighDistanceSpectrum.offResidual T R).card / (2*k).choose k := by
    apply (Nat.le_div_iff_mul_le (Nat.choose_pos (by omega))).mpr
    simpa [HighDistanceSpectrum.offResidual, Nat.mul_comm] using hcount
  have bound := HighDistanceSpectrum.lower_of_minor_count PI hd hp hp2 hW hm C hcut' B R V hv _ hc I hI hcount'
  have h : Fintype.card (Code T) - (Fintype.card (Code T) - j) = j := by omega
  simpa [h] using bound

/-- Full ordinary CP spectrum using the all-depth injective shadow law. -/
theorem exact_spectrum_multiple [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] (H : StrongDistance T s) (t : ℕ) (hs : s+t < k)
    {d Q p : ℤ} {e : ℕ}
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^e ∣ d*Q) (hm : 2*d ≤ p^e)
    (hw : 0 < weight2 k s t)
    (hcut : d.natAbs^2 * (2*(2*k).choose (k-t)) ≤ weight2 k s t * (2*k).choose k)
    (j : ℕ) (hj : j ≤ Fintype.card (Code T)) :
    ExactSpectrum T d Q j :=
  spectrum_of_incidence (projectionInjective_of_strong H (by omega))
    (weight2 k s t) (2*(2*k).choose (k-t)) hw
    (fun _ hx => surviving_count_shadow_multiple H hs hx)
    hd hp hp2 hW hm hcut j hj

/-- Fixed-alphabet list-shadow theorem: t may exceed the injective threshold.
The natural-number gap is h(2k−s−2t)−(h−1)(k−t). The cap is its integer
Plotkin quotient, not an assumption on the number of codewords. -/
theorem exact_spectrum_list [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] (H : StrongDistance T s) (t : ℕ) (hs : s < k)
    (hgap : 0 < listGap (Fintype.card α) k s t)
    {d Q p : ℤ} {e : ℕ}
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^e ∣ d*Q) (hm : 2*d ≤ p^e)
    (hw : 0 < weight2 k s t)
    (hcut : d.natAbs^2 * (2*(2*k).choose (k-t)*listCap (Fintype.card α) k s t) ≤
      weight2 k s t * (2*k).choose k)
    (j : ℕ) (hj : j ≤ Fintype.card (Code T)) :
    ExactSpectrum T d Q j :=
  spectrum_of_incidence (projectionInjective_of_strong H hs)
    (weight2 k s t) (2*(2*k).choose (k-t)*listCap (Fintype.card α) k s t) hw
    (fun _ hx => surviving_count_list_shadow H hs hx hgap)
    hd hp hp2 hW hm hcut j hj

end ListShadowSpectrum

#print axioms ListShadowSpectrum.exact_spectrum_multiple
#print axioms ListShadowSpectrum.exact_spectrum_list
