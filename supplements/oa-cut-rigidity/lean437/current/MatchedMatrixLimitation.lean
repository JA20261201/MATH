import OAGeneralRigidity
import Mathlib.RingTheory.Nilpotent.Basic

namespace MatchedMatrixLimitation
open scoped BigOperators
open Matrix Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def cell (a b : ι) : Matrix ι ι ℂ := fun i j => if i=a ∧ j=b then 1 else 0

theorem cell_mul_apply (a b : ι) (K : Matrix ι ι ℂ) (i j : ι) :
    (cell a b * K) i j = if i=a then K b j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i=a
  · simp [cell,hi,ite_mul]
  · simp [cell,hi]

theorem cell_sq (a b : ι) (hne : a ≠ b) : cell a b * cell a b = 0 := by
  ext i j
  simp [cell_mul_apply,cell,Ne.symm hne]

/-- A one-row modification of the identity, whose a-column vanishes. -/
theorem projection_rank (a b : ι) (K : Matrix ι ι ℂ) (hK : K b a=1) :
    ((1 : Matrix ι ι ℂ)-cell a b*K).rank = Fintype.card ι-1 := by
  classical
  let P : Matrix ι ι ℂ := 1-cell a b*K
  let G := (Finset.univ : Finset ι).erase a
  have hsub : P.submatrix (fun i : G => i.val) (fun i : G => i.val) = 1 := by
    ext i j
    have hia : i.val ≠ a := (Finset.mem_erase.mp i.property).1
    by_cases h : i = j
    · subst j; simp [P,cell_mul_apply,hia]
    · have hv : i.val ≠ j.val := fun he => h (Subtype.ext he)
      simp [P,cell_mul_apply,hia,h,hv]
  have hlo := Matrix.rank_submatrix_le P (fun i : G => i.val) (fun i : G => i.val)
  rw [hsub,Matrix.rank_one,Fintype.card_coe] at hlo
  have hG : G.card = Fintype.card ι-1 := by simp [G]
  rw [hG] at hlo
  have hker : Pi.single a (1:ℂ) ∈ LinearMap.ker P.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    ext i
    by_cases hi : i=a
    · subst i; simp [P,cell_mul_apply,hK]
    · simp [P,cell_mul_apply,hi]
  have hkne : LinearMap.ker P.mulVecLin ≠ ⊥ := by
    intro he
    rw [he,Submodule.mem_bot] at hker
    have hh := congrFun hker a
    simp at hh
  have hp := Submodule.one_le_finrank_iff.mpr hkne
  have he := P.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Matrix.finrank_range_mulVecLin] at he
  change P.rank = Fintype.card ι-1
  omega

/-- Actual scaled matrix of a matched one-cell residual. The correction is
square-zero, and it has the required opposite entry. -/
theorem normalized_rank {d : ℂ} (hd : d ≠ 0) (a b : ι) (hne : a ≠ b)
    (K : Matrix ι ι ℂ) (hK : K*K=0) (hentry : K b a=1) :
    ((1 : Matrix ι ι ℂ)+d•K+d⁻¹•cell a b).rank = Fintype.card ι-1 := by
  let E := cell a b
  have hE : E*E=0 := cell_sq a b hne
  let L : Matrix ι ι ℂ := 1+d⁻¹•E
  let R : Matrix ι ι ℂ := 1+d•K
  let P : Matrix ι ι ℂ := 1-E*K
  have hunitL : IsUnit L := by
    apply IsNilpotent.isUnit_one_add
    refine ⟨2,?_⟩
    rw [pow_two, smul_mul_smul,hE,smul_zero]
  have hunitR : IsUnit R := by
    apply IsNilpotent.isUnit_one_add
    refine ⟨2,?_⟩
    rw [pow_two, smul_mul_smul,hK,smul_zero]
  have hCross : E*K*(d•K)=0 := by
    rw [Matrix.mul_smul,mul_assoc,hK,mul_zero,smul_zero]
  have hPR : P*R=1+d•K-E*K := by
    dsimp [P,R]
    rw [sub_mul,one_mul,mul_add,mul_one,hCross,add_zero]
  have hfact : L*(P*R) = 1+d•K+d⁻¹•E := by
    rw [hPR]
    dsimp [L]
    simp only [add_mul,mul_sub,mul_add,mul_one,one_mul, smul_mul_assoc,Matrix.mul_smul,
      smul_smul,inv_mul_cancel₀ hd,one_smul,←mul_assoc,hE,zero_mul,smul_zero]
    abel
  have unitDetL := (Matrix.isUnit_iff_isUnit_det _).mp hunitL
  have unitDetR := (Matrix.isUnit_iff_isUnit_det _).mp hunitR
  rw [←hfact,Matrix.rank_mul_eq_right_of_det_ne_zero L _ (isUnit_iff_ne_zero.mp unitDetL),
    Matrix.rank_mul_eq_left_of_det_ne_zero R P (isUnit_iff_ne_zero.mp unitDetR)]
  exact projection_rank a b K hentry

end MatchedMatrixLimitation
#print axioms MatchedMatrixLimitation.projection_rank
#print axioms MatchedMatrixLimitation.normalized_rank
