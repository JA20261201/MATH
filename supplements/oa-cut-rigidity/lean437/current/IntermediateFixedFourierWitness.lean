import IntermediateFixedWitness
import FourierMatchedWitness
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity OLS3Application
namespace IntermediateFixedFourierWitness
set_option linter.unusedSimpArgs false
open FourierMatchedWitness (omega3 omega_quad omega_cube)

def v (a : Fin 3) : ℂ := ![23/16,-3/16,0] a
def F7 (s : Fin 7) (i : Fin 4) (a : Fin 3) : ℂ :=
  let aa := if i=3 then 2*a else a
  if hs : s.val<3 then
    if i=0 then v a / 3 else FourierMatchedWitness.f ⟨s.val,hs⟩ aa * FourierMatchedWitness.scale 334 aa
  else if ht : s.val<6 then
    let t : Fin 3 := ⟨s.val-3,by omega⟩
    if i=0 then MatchedLayerWitness.delta a 2 / 334 - v a
    else if i=1 then MatchedLayerWitness.delta aa t * FourierMatchedWitness.scale 334 aa
    else if i=2 then MatchedLayerWitness.delta aa (t+2) * FourierMatchedWitness.scale 334 aa
    else MatchedLayerWitness.delta aa (t+1) * FourierMatchedWitness.scale 334 aa
  else
    if i=0 then MatchedLayerWitness.delta a 0 - 334^3 * v a else MatchedLayerWitness.delta aa 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_cp16_seven : CPAtMost IntermediateFixedWitness.A16 7 := by
  refine ⟨F7,?_⟩
  intro w
  rcases MatchedLayerWitness.fin3_cases (w 0) with h0|h0|h0 <;> rcases MatchedLayerWitness.fin3_cases (w 1) with h1|h1|h1 <;> rcases MatchedLayerWitness.fin3_cases (w 2) with h2|h2|h2 <;> rcases MatchedLayerWitness.fin3_cases (w 3) with h3|h3|h3 <;>
    simp [IntermediateFixedWitness.A16,IntermediateFixedWitness.Z16,indicator,OLS,IntermediateFixedWitness.B16,IntermediateFixedWitness.R16,IntermediateFixedWitness.P0,IntermediateFixedWitness.P1,IntermediateFixedWitness.P2,IntermediateFixedWitness.P3,Fin.sum_univ_succ,Fin.prod_univ_succ,F7,v,FourierMatchedWitness.f,FourierMatchedWitness.scale,MatchedLayerWitness.delta,h0,h1,h2,h3] <;>
    ring_nf <;> simp only [omega_quad,omega_cube] <;> ring

theorem exists_intermediate_seven : IsFullOA OLS ∧ Fintype.card (Code OLS)=9 ∧ ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ), OAEnergy.energy R = 236 ∧ (∀ w, (Z w:ℂ)=16*V w) ∧ (∀ w, 16*V w=16*indicator OLS w+(R w:ℂ)+512*(B w:ℂ)) ∧ CPAtMost V 7 := by
  exact ⟨full,by simpa using card_code OLS full,IntermediateFixedWitness.A16,IntermediateFixedWitness.Z16,IntermediateFixedWitness.B16,IntermediateFixedWitness.R16,IntermediateFixedWitness.energy16,IntermediateFixedWitness.grid_integral16,IntermediateFixedWitness.grid_identity16,actual_cp16_seven⟩

def codeword (a b : Fin 3) : Code OLS := ⟨![a,b,a+b,a+2*b],by simp [OLS]⟩
def selected (i : Fin 7) : Code OLS := codeword (![0,2,0,2,0,1,2] i) (![0,0,1,1,2,2,2] i)
def cut01 : Cut 2 := ⟨{0,1},by decide⟩
def minor16 : Matrix (Fin 7) (Fin 7) ℤ := (intFlat cut01 OLS IntermediateFixedWitness.Z16).submatrix selected selected

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_upper : minor16.IsUpperTriangular := by
  change ∀ i j : Fin 7, j < i → minor16 i j = 0
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | decide | (norm_num at hij)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor_diag : ∀ i : Fin 7, minor16 i i ≠ 0 := by decide

theorem actual_rank16_lower (r : ℕ) (hcp : CPAtMost IntermediateFixedWitness.A16 r) : 7 ≤ r := by
  classical
  have hd : minor16.det ≠ 0 := minor_upper.det_ne_zero_iff.mpr minor_diag
  have hdc : (minor16.map (fun z : ℤ => (z:ℂ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hd
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdc)
  have hr := Matrix.rank_of_isUnit _ hu
  have eq : minor16.map (fun z : ℤ => (z:ℂ)) = (16:ℂ) • (flat cut01 OLS IntermediateFixedWitness.A16).submatrix selected selected := by
    ext i j
    exact IntermediateFixedWitness.grid_integral16 _
  rw [eq,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num : (16:ℂ) ≠ 0))] at hr
  have hs := Matrix.rank_submatrix_le (flat cut01 OLS IntermediateFixedWitness.A16) selected selected
  rw [hr] at hs
  simpa using hs.trans (flat_rank_le hcp OLS cut01)

theorem actual_rank16_exact : IsLeast {r : ℕ | CPAtMost IntermediateFixedWitness.A16 r} 7 := by
  exact ⟨actual_cp16_seven,fun r hr => actual_rank16_lower r hr⟩

end IntermediateFixedFourierWitness
#print axioms IntermediateFixedFourierWitness.actual_cp16_seven
#print axioms IntermediateFixedFourierWitness.exists_intermediate_seven
#print axioms IntermediateFixedFourierWitness.actual_rank16_exact
