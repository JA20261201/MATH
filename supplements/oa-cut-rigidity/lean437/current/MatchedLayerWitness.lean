import OLS3Application

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity OLS3Application
namespace MatchedLayerWitness

/-- The exact matched-grid correction and residual move the old and new
layers in opposite directions along mode zero. -/
def B (w : W) : ℤ :=
  if w 0 = 0 ∧ w 2 = 1 + w 1 ∧ w 3 = 1 + 2*w 1 then 1 else 0
def R (w : W) : ℤ :=
  if w 0 = 1 ∧ w 1 ≠ 2 ∧ w 2 = w 1 ∧ w 3 = 2*w 1 then 1 else 0
noncomputable def A (d : ℤ) : Tensor 2 (Fin 3) :=
  fun w => indicator OLS w + (d:ℂ)*(B w:ℂ) + (R w:ℂ)/(d:ℂ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy_eq : OAEnergy.energy R = 2 := by decide

def Z (d : ℤ) (w : W) : ℤ :=
  d*(if OLS w then 1 else 0) + d*d*B w + R w

theorem grid_identity (d : ℤ) (hd : 2 ≤ d) :
    ∀ w, (d:ℂ)*A d w = (d:ℂ)*indicator OLS w + (R w:ℂ) +
      ((d*d:ℤ):ℂ)*(B w:ℂ) := by
  intro w
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold A
  push_cast
  field_simp
  ring

theorem grid_integral (d : ℤ) (hd : 2 ≤ d) :
    ∀ w, (Z d w:ℂ) = (d:ℂ)*A d w := by
  intro w
  rw [grid_identity d hd]
  by_cases h : OLS w <;> simp [Z,indicator,h] <;> ring

/-- Four-term factors for two diagonal cells plus three shifted-diagonal
cells, with third alphabet relabeled by multiplication by 2. -/
def left (d : ℂ) (s i : Fin 3) : ℂ :=
  if s=0 then ![0,d,0] i
  else if s=1 then ![2*d,1,d^2] i
  else ![-2*d^2,-d,0] i

def right (d : ℂ) (s i : Fin 3) : ℂ :=
  if s=0 then ![-1/(2*d^2),1/(2*d),1] i
  else if s=1 then ![1/d,0,0] i
  else ![1/(2*d^2),-1/(2*d),0] i

def coeff (s i : Fin 3) : ℂ :=
  if s=0 then ![1,0,0] i
  else if s=1 then ![0,1,0] i
  else ![-1,2,0] i

def remCoeff (i : Fin 3) : ℂ := ![1,-2,1] i

def delta (a b : Fin 3) : ℂ := if a=b then 1 else 0

def layer (d : ℂ) (i : Fin 3) : ℂ := ![1,1/d,0] i

def F (d : ℂ) (s : Fin 8) (i : Fin 4) (a : Fin 3) : ℂ :=
  if h : s.val < 3 then
    if i=0 then layer d a else if i=1 then coeff ⟨s.val,h⟩ a
    else if i=2 then left d ⟨s.val,h⟩ a else right d ⟨s.val,h⟩ (2*a)
  else if s=3 then
    if i=0 then layer d a else if i=1 then remCoeff a
    else if i=2 then d * delta a 0 else delta (2*a) 1
  else if s=4 then
    if i=0 then delta a 0 else if i=1 then delta a 2
    else if i=2 then delta a 2 else delta a 1
  else
    let j : Fin 3 := ⟨s.val-5, by omega⟩
    if i=0 then delta a 2 else if i=1 then delta a j
    else if i=2 then delta a (2+j) else delta a (2+2*j)

theorem fin3_cases (x : Fin 3) : x=0 ∨ x=1 ∨ x=2 := by fin_cases x <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem actual_cp (d : ℤ) (hd : 2 ≤ d) : CPAtMost (A d) 8 := by
  refine ⟨F (d:ℂ),?_⟩
  intro w
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rcases fin3_cases (w 0) with h0|h0|h0 <;> rcases fin3_cases (w 1) with h1|h1|h1 <;> rcases fin3_cases (w 2) with h2|h2|h2 <;> rcases fin3_cases (w 3) with h3|h3|h3 <;>
    simp [A,indicator,OLS,B,R,Fin.sum_univ_succ,Fin.prod_univ_succ,F,layer,coeff,left,right,remCoeff,delta,h0,h1,h2,h3] <;>
    field_simp <;> ring

theorem exists_matched_rank_eight_energy_two (d : ℤ) (hd : 2 ≤ d) :
    IsFullOA OLS ∧ Fintype.card (Code OLS) = 9 ∧
      ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ),
        OAEnergy.energy R = 2 ∧
        (∀ w, (Z w:ℂ) = (d:ℂ)*V w) ∧
        (∀ w, (d:ℂ)*V w = (d:ℂ)*indicator OLS w + (R w:ℂ) +
          ((d*d:ℤ):ℂ)*(B w:ℂ)) ∧ CPAtMost V 8 := by
  exact ⟨full,by simpa using card_code OLS full,A d,Z d,B,R,energy_eq,grid_integral d hd,grid_identity d hd,actual_cp d hd⟩

end MatchedLayerWitness
#print axioms MatchedLayerWitness.energy_eq
#print axioms MatchedLayerWitness.actual_cp
#print axioms MatchedLayerWitness.exists_matched_rank_eight_energy_two
