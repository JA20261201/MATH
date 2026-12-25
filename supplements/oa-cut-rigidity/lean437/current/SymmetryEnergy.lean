import OAGeneralRigidity
import SpectrumMatrix

/-! An actual CP rank obstruction for low-energy invariant arithmetic lifts.
An injective finite orbit of any nonzero residual class consumes one unit
of integer energy per coordinate. No Fourier sparsity assumption is used. -/
noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity
namespace SymmetryEnergy
universe u v
variable {α : Type u} {k : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem orbit_residue_energy [Fintype α] {T : Word k α → Prop}
    (H : Type v) [Fintype H] (act : H → Word k α → Word k α)
    (hinj : ∀ w, Function.Injective (fun h => act h w))
    (hT : ∀ h w, T (act h w) ↔ T w)
    (V : Tensor k α) (hV : ∀ h w, V (act h w)=V w)
    (d Q : ℤ) (B R : Word k α → ℤ)
    (hmodel : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (hsmall : OAEnergy.energy R < Fintype.card H) :
    ∀ w, d*Q ∣ R w := by
  classical
  intro w
  by_contra hn
  have hR (h : H) : R (act h w) ≠ 0 := by
    intro hz
    have hi : indicator T (act h w) = indicator T w := by
      simp [indicator,hT h w]
    have ha := hmodel (act h w)
    rw [hV h w,hi,hz,Int.cast_zero,add_zero,hmodel w] at ha
    have he : R w = (d*Q)*(B (act h w)-B w) := by
      apply Int.cast_injective (α:=ℂ)
      push_cast at ha ⊢
      linear_combination ha
    exact hn ⟨_,he⟩
  let S := Finset.univ.image (fun h : H => act h w)
  have hcard : S.card = Fintype.card H := by
    simp [S,Finset.card_image_of_injective _ (hinj w)]
  have hbound : S.card ≤ OAEnergy.energy R := by
    calc
      _ = ∑ _i ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ S, (R i).natAbs^2 := Finset.sum_le_sum (fun i hi => by
        obtain ⟨h,_,rfl⟩ := Finset.mem_image.mp hi
        exact Nat.one_le_pow _ _ (Int.natAbs_pos.mpr (hR h)))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

theorem full_rank_of_orbit_energy [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (c : Cut k)
    (H : Type v) [Fintype H] (act : H → Word k α → Word k α)
    (hinj : ∀ w, Function.Injective (fun h => act h w))
    (hT : ∀ h w, T (act h w) ↔ T w)
    (V : Tensor k α) (hV : ∀ h w, V (act h w)=V w)
    {d Q p : ℤ} (hd : d ≠ 0) (hp : Prime p) (hp2 : 2 ≤ p) (hQ : p ∣ Q)
    (B R : Word k α → ℤ)
    (hmodel : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (hsmall : OAEnergy.energy R < Fintype.card H)
    (r : ℕ) (hcp : CPAtMost V r) :
    Fintype.card (Code T) ≤ r := by
  classical
  choose C hC using orbit_residue_energy H act hinj hT V hV d Q B R hmodel hsmall
  have hv (w : Word k α) : V w = indicator T w + (Q : ℂ) * ((B w+C w : ℤ) : ℂ) := by
    apply mul_left_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast hd)
    rw [hmodel,hC]
    push_cast
    ring
  let L := intFlat c T (fun w => B w+C w)
  let M : Matrix (Code T) (Code T) ℤ := Matrix.diagonal (fun _ => 1) + Q • L
  have hdet : M.det ≠ 0 := OASpectrumMatrix.diagonal_lift_det_ne_zero hp hp2
    (e:=1) (by simpa using hQ) (fun _ => 1) (fun _ => by simpa using hp.not_dvd_one) L
  have heq : (Int.castRingHom ℂ).mapMatrix M = flat c T V := by
    ext i j
    change (M i j : ℂ) = V (mix c.val true i.val j.val)
    rw [hv]
    have hi := congrFun (congrFun (flat_indicator D c) i) j
    change indicator T (mix c.val true i.val j.val) = (1 : Matrix (Code T) (Code T) ℂ) i j at hi
    rw [hi]
    simp only [M,Matrix.add_apply,Matrix.smul_apply]
    by_cases h : i=j <;> simp [L,intFlat,Matrix.one_apply,h]
  apply lower_of_det hcp T c
  intro h
  have hn : (Int.castRingHom ℂ) M.det ≠ 0 := by
    change (M.det : ℂ) ≠ 0
    exact_mod_cast hdet
  apply hn
  rw [RingHom.map_det,heq,h]

end SymmetryEnergy
#print axioms SymmetryEnergy.orbit_residue_energy
#print axioms SymmetryEnergy.full_rank_of_orbit_energy
