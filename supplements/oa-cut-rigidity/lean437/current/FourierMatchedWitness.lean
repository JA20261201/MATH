import MatchedLayerWitness
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity OLS3Application
namespace FourierMatchedWitness
set_option linter.unusedSimpArgs false

def omega3 : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

theorem omega_quad : omega3^2 = -omega3-1 := by
  have hs : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  unfold omega3
  calc
    _ = (1-2*(Real.sqrt 3:ℂ)*Complex.I+(Real.sqrt 3:ℂ)^2*Complex.I^2)/4 := by ring
    _ = _ := by rw [hs,Complex.I_sq]; ring

theorem omega_cube : omega3^3 = 1 := by
  calc
    _ = omega3^2*omega3 := by ring
    _ = (-omega3-1)*omega3 := by rw [omega_quad]
    _ = 1 := by ring_nf; rw [omega_quad]; ring

abbrev delta := MatchedLayerWitness.delta
def f (l a : Fin 3) : ℂ := if l=0 then 1 else if l=1 then ![1,omega3,-1-omega3] a else ![1,-1-omega3,omega3] a
def v (d : ℂ) (a : Fin 3) : ℂ := ![1,1/d,0] a
def scale (d : ℂ) (a : Fin 3) : ℂ := if a=2 then d else 1

def R (m : ℕ) (w : W) : ℤ := if w 0=1 ∧ (w 1).val < m ∧ w 2=w 1 ∧ w 3=2*w 1 then 1 else 0
noncomputable def A (m : ℕ) (d : ℤ) : Tensor 2 (Fin 3) := fun w => indicator OLS w + (d:ℂ)*(MatchedLayerWitness.B w:ℂ) + (R m w:ℂ)/(d:ℂ)
def Z (m : ℕ) (d : ℤ) (w : W) : ℤ := d*(if OLS w then 1 else 0)+d*d*MatchedLayerWitness.B w+R m w

def F (m : ℕ) (d : ℂ) (s : ℕ) (i : Fin 4) (a : Fin 3) : ℂ :=
  let aa := if i=3 then 2*a else a
  if hs : s<3 then
    if i=0 then v d a/3 else f ⟨s,hs⟩ aa * scale d aa
  else if ht : s<6 then
    let t : Fin 3 := ⟨s-3,by omega⟩
    if i=0 then delta a 2/d-v d a
    else if i=1 then delta aa t * scale d aa
    else if i=2 then delta aa (t+2) * scale d aa
    else delta aa (t+1) * scale d aa
  else
    let t : Fin 3 := ⟨(s-6+m)%3,by omega⟩
    if i=0 then delta a 0 - (if t=2 then d^3 else 1)*v d a else delta aa t

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_cp_one (d : ℤ) (hd : 2 ≤ d) : CPAtMost (A 1 d) 8 := by
  refine ⟨fun s => F 1 (d:ℂ) s.val,?_⟩
  intro w
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rcases MatchedLayerWitness.fin3_cases (w 0) with h0|h0|h0 <;> rcases MatchedLayerWitness.fin3_cases (w 1) with h1|h1|h1 <;> rcases MatchedLayerWitness.fin3_cases (w 2) with h2|h2|h2 <;> rcases MatchedLayerWitness.fin3_cases (w 3) with h3|h3|h3 <;>
    simp [A,indicator,OLS,MatchedLayerWitness.B,R,Fin.sum_univ_succ,Fin.prod_univ_succ,F,f,v,scale,MatchedLayerWitness.delta,h0,h1,h2,h3] <;>
    field_simp <;> ring_nf <;> simp only [omega_quad,omega_cube] <;> ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_cp_two (d : ℤ) (hd : 2 ≤ d) : CPAtMost (A 2 d) 7 := by
  refine ⟨fun s => F 2 (d:ℂ) s.val,?_⟩
  intro w
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rcases MatchedLayerWitness.fin3_cases (w 0) with h0|h0|h0 <;> rcases MatchedLayerWitness.fin3_cases (w 1) with h1|h1|h1 <;> rcases MatchedLayerWitness.fin3_cases (w 2) with h2|h2|h2 <;> rcases MatchedLayerWitness.fin3_cases (w 3) with h3|h3|h3 <;>
    simp [A,indicator,OLS,MatchedLayerWitness.B,R,Fin.sum_univ_succ,Fin.prod_univ_succ,F,f,v,scale,MatchedLayerWitness.delta,h0,h1,h2,h3] <;>
    field_simp <;> ring_nf <;> simp only [omega_quad,omega_cube] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy_one : OAEnergy.energy (R 1) = 1 := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy_two : OAEnergy.energy (R 2) = 2 := by decide

theorem grid_identity (m : ℕ) (d : ℤ) (hd : 2 ≤ d) : ∀ w, (d:ℂ)*A m d w = (d:ℂ)*indicator OLS w + (R m w:ℂ) + ((d*d:ℤ):ℂ)*(MatchedLayerWitness.B w:ℂ) := by
  intro w
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold A
  push_cast
  field_simp
  ring

theorem grid_integral (m : ℕ) (d : ℤ) (hd : 2 ≤ d) : ∀ w, (Z m d w:ℂ) = (d:ℂ)*A m d w := by
  intro w
  rw [grid_identity m d hd]
  by_cases h : OLS w <;> simp [Z,indicator,h] <;> ring

theorem exists_one (d : ℤ) (hd : 2≤d) : IsFullOA OLS ∧ Fintype.card (Code OLS)=9 ∧ ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ), OAEnergy.energy R=1 ∧ (∀ w,(Z w:ℂ)=(d:ℂ)*V w) ∧ (∀ w,(d:ℂ)*V w=(d:ℂ)*indicator OLS w+(R w:ℂ)+((d*d:ℤ):ℂ)*(B w:ℂ)) ∧ CPAtMost V 8 := by
  exact ⟨full,by simpa using card_code OLS full,A 1 d,Z 1 d,MatchedLayerWitness.B,R 1,energy_one,grid_integral 1 d hd,grid_identity 1 d hd,actual_cp_one d hd⟩
theorem exists_two (d : ℤ) (hd : 2≤d) : IsFullOA OLS ∧ Fintype.card (Code OLS)=9 ∧ ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ), OAEnergy.energy R=2 ∧ (∀ w,(Z w:ℂ)=(d:ℂ)*V w) ∧ (∀ w,(d:ℂ)*V w=(d:ℂ)*indicator OLS w+(R w:ℂ)+((d*d:ℤ):ℂ)*(B w:ℂ)) ∧ CPAtMost V 7 := by
  exact ⟨full,by simpa using card_code OLS full,A 2 d,Z 2 d,MatchedLayerWitness.B,R 2,energy_two,grid_integral 2 d hd,grid_identity 2 d hd,actual_cp_two d hd⟩
end FourierMatchedWitness
#print axioms FourierMatchedWitness.actual_cp_one
#print axioms FourierMatchedWitness.actual_cp_two
#print axioms FourierMatchedWitness.exists_one
#print axioms FourierMatchedWitness.exists_two
