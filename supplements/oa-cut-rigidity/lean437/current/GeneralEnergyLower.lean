import OAGeneralRigidity
import SpectrumMatrix

noncomputable section
open scoped BigOperators
open Finset Matrix OAGeneralCuts OAGeneralRigidity
namespace GeneralEnergyLower
universe u
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem one_lift_det_ne_zero (K : Matrix ι ι ℤ) {Q : ℤ} (hQ : 2≤Q) : (1+Q • K).det ≠ 0 := by
  apply OASpectrumMatrix.det_of_divisible_kernel hQ
  intro x hx i
  have hi := congrFun hx i
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
  refine ⟨-((K *ᵥ x) i),?_⟩
  rw [mul_neg]
  omega

variable {k : ℕ} {α : Type u}

theorem flat_rank_add_energy [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (c : Cut k) {d Q : ℤ} (hd : 0<d) (hQ : 2≤Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w + (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    : Fintype.card (Code T) ≤ (flat c T V).rank + OAEnergy.energy R := by
  classical
  let U := ModErrors.support (intFlat c T R)
  let H := U.image Prod.fst
  let G := (Finset.univ : Finset (Code T)) \ H
  let K : Matrix G G ℤ := (intFlat c T B).submatrix Subtype.val Subtype.val
  let S : Matrix G G ℤ := 1+Q • K
  have hclean (i : G) (j : Code T) : intFlat c T R i.val j = 0 := by
    by_contra hn
    have hi := (Finset.mem_sdiff.mp i.property).2
    apply hi
    exact Finset.mem_image.mpr ⟨(i.val,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,rfl⟩
  have hdet : S.det ≠ 0 := one_lift_det_ne_zero K hQ
  have hdc : (S.map (fun z : ℤ => (z:ℂ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdc)
  have hrank := Matrix.rank_of_isUnit _ hu
  have eq : S.map (fun z : ℤ => (z:ℂ)) = (flat c T V).submatrix (fun i : G => i.val) (fun i : G => i.val) := by
    ext i j
    change ((S i j:ℤ):ℂ) = V (mix c.val true i.val.val j.val.val)
    apply mul_left_cancel₀ (show (d:ℂ) ≠ 0 by exact_mod_cast (ne_of_gt hd))
    rw [hV]
    have hid := congrFun (congrFun (flat_indicator D c) i.val) j.val
    change indicator T (mix c.val true i.val.val j.val.val) = (1 : Matrix (Code T) (Code T) ℂ) i.val j.val at hid
    rw [hid]
    have hf : R (mix c.val true i.val.val j.val.val) = 0 := hclean i j.val
    rw [hf]
    simp only [S,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,K,Matrix.submatrix_apply,intFlat]
    by_cases hij : i=j
    · subst j
      simp; ring
    · have hv : i.val≠j.val := fun h => hij (Subtype.ext h)
      simp [hij,hv]; ring
  have hsub := Matrix.rank_submatrix_le (flat c T V) (fun i : G => i.val) (fun i : G => i.val)
  rw [← eq,hrank,Fintype.card_coe] at hsub
  have hH : H.card ≤ U.card := Finset.card_image_le
  have hU : U.card ≤ (Finset.univ.filter (fun w : Word k α => R w ≠ 0)).card := local_card_le_global D R c
  have hE : (Finset.univ.filter (fun w : Word k α => R w ≠ 0)).card ≤ OAEnergy.energy R := by
    let F := (Finset.univ : Finset (Word k α)).filter (fun w => R w ≠ 0)
    calc
      _ = ∑ _w ∈ F, (1:ℕ) := by simp [F]
      _ ≤ ∑ w ∈ F, (R w).natAbs^2 := Finset.sum_le_sum (fun w hw => Nat.one_le_pow _ _ (Int.natAbs_pos.mpr (Finset.mem_filter.mp hw).2))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F) (fun _ _ _ => Nat.zero_le _)
  have hG : G.card+H.card=Fintype.card (Code T) := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  omega
theorem rank_add_energy [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (c : Cut k) {d Q : ℤ} (hd : 0<d) (hQ : 2≤Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w + (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (r : ℕ) (hc : CPAtMost V r) : Fintype.card (Code T) ≤ r+OAEnergy.energy R := by
  exact (flat_rank_add_energy D c hd hQ B R V hV).trans
    (Nat.add_le_add_right (flat_rank_le hc T c) _)
end GeneralEnergyLower
#print axioms GeneralEnergyLower.one_lift_det_ne_zero
#print axioms GeneralEnergyLower.rank_add_energy
