import FourierMatchedWitness

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity OLS3Application
namespace FourierThirdWitness

abbrev Dlast (w : W) : Prop := w 1=2 ∧ w 2=2 ∧ w 3=1
def R (d : ℤ) (w : W) : ℤ := if w 0=0 ∧ Dlast w then -d else FourierMatchedWitness.R 2 w
def B (d : ℤ) (w : W) : ℤ := MatchedLayerWitness.B w +
  (if w 0=0 ∧ Dlast w then d*d else if w 0=1 ∧ Dlast w then d else 0)
noncomputable def A (d : ℤ) : Tensor 2 (Fin 3) :=
  fun w => indicator OLS w + (d:ℂ)*(B d w:ℂ) + (R d w:ℂ)/(d:ℂ)
def Z (d : ℤ) (w : W) : ℤ := d*(if OLS w then 1 else 0)+d*d*B d w+R d w

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_cp_three (d : ℤ) (hd : 2 ≤ d) : CPAtMost (A d) 6 := by
  refine ⟨fun s => FourierMatchedWitness.F 2 (d:ℂ) s.val,?_⟩
  intro w
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rcases MatchedLayerWitness.fin3_cases (w 0) with h0|h0|h0 <;> rcases MatchedLayerWitness.fin3_cases (w 1) with h1|h1|h1 <;> rcases MatchedLayerWitness.fin3_cases (w 2) with h2|h2|h2 <;> rcases MatchedLayerWitness.fin3_cases (w 3) with h3|h3|h3 <;>
    simp [A,indicator,OLS,MatchedLayerWitness.B,R,B,Dlast,FourierMatchedWitness.R,Fin.sum_univ_succ,Fin.prod_univ_succ,FourierMatchedWitness.F,FourierMatchedWitness.f,FourierMatchedWitness.v,FourierMatchedWitness.scale,MatchedLayerWitness.delta,h0,h1,h2,h3] <;>
    field_simp <;> ring_nf <;> simp only [FourierMatchedWitness.omega_quad,FourierMatchedWitness.omega_cube] <;> ring

def endpoint (w : W) : ℕ := if w 0=0 ∧ Dlast w then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem endpoint_count : ∑ w : W, endpoint w = 1 := by decide

theorem energy_three (d : ℤ) : OAEnergy.energy (R d) = d.natAbs^2+2 := by
  classical
  unfold OAEnergy.energy
  have hp (w : W) : (R d w).natAbs^2 = d.natAbs^2 * endpoint w + (FourierMatchedWitness.R 2 w).natAbs^2 := by
    by_cases h : w 0=0 ∧ Dlast w
    · rw [R, ite_eq_left h, endpoint, ite_eq_left h, FourierMatchedWitness.R]
      have hn : ¬ (w 0=1 ∧ (w 1).val < 2 ∧ w 2=w 1 ∧ w 3=2*w 1) := by
        simp [h.1]
      rw [ite_eq_right hn]
      simp
    · simp [R,endpoint,h]
  simp only [hp,Finset.sum_add_distrib,← Finset.mul_sum,endpoint_count,mul_one]
  exact congrArg (d.natAbs^2 + ·) FourierMatchedWitness.energy_two

theorem grid_identity (d : ℤ) (hd : 2 ≤ d) : ∀ w, (d:ℂ)*A d w = (d:ℂ)*indicator OLS w + (R d w:ℂ) + ((d*d:ℤ):ℂ)*(B d w:ℂ) := by
  intro w
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold A
  push_cast
  field_simp
  ring

theorem grid_integral (d : ℤ) (hd : 2 ≤ d) : ∀ w, (Z d w:ℂ) = (d:ℂ)*A d w := by
  intro w
  rw [grid_identity d hd]
  by_cases h : OLS w <;> simp [Z,indicator,h] <;> ring

theorem exists_three (d : ℤ) (hd : 2≤d) : IsFullOA OLS ∧ Fintype.card (Code OLS)=9 ∧ ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ), OAEnergy.energy R=d.natAbs^2+2 ∧ (∀ w,(Z w:ℂ)=(d:ℂ)*V w) ∧ (∀ w,(d:ℂ)*V w=(d:ℂ)*indicator OLS w+(R w:ℂ)+((d*d:ℤ):ℂ)*(B w:ℂ)) ∧ CPAtMost V 6 := by
  exact ⟨full,by simpa using card_code OLS full,A d,Z d,B d,R d,energy_three d,grid_integral d hd,grid_identity d hd,actual_cp_three d hd⟩

end FourierThirdWitness
#print axioms FourierThirdWitness.actual_cp_three
#print axioms FourierThirdWitness.energy_three
#print axioms FourierThirdWitness.exists_three
