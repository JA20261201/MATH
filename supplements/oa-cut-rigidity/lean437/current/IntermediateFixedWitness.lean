import MatchedLayerWitness

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity OLS3Application
namespace IntermediateFixedWitness
set_option linter.unusedSimpArgs false

abbrev P0 (w : W) := w 0 = 0 ∧ w 1 ≠ 2 ∧ w 2 = w 1 ∧ w 3 = 2*w 1
abbrev P1 (w : W) := w 0 = 0 ∧ w 2 = 1 + w 1 ∧ w 3 = 1 + 2*w 1
abbrev P2 (w : W) := w 0 = 1 ∧ w 2 = 1 + w 1 ∧ w 3 = 1 + 2*w 1
abbrev P3 (w : W) := w 0 = 1 ∧ w 1 ≠ 2 ∧ w 2 = w 1 ∧ w 3 = 2*w 1

def f1 (_x : ℂ) (s : Fin 4) (a : Fin 3) : ℂ := if s=0 then ![1,0,0] a else if s=1 then ![0,1,0] a else if s=2 then ![1,1,0] a else ![-1,-1,1] a
def f2 (x : ℂ) (s : Fin 4) (a : Fin 3) : ℂ := if s=0 then ![0,1,0] a else if s=1 then ![-x,-x^2,1] a else if s=2 then ![1,x,0] a else ![1,0,0] a
def f3 (x : ℂ) (s : Fin 4) (a : Fin 3) : ℂ := if s=0 then ![-x^2,-x,1] a else if s=1 then ![1,0,0] a else if s=2 then ![x,1,0] a else ![0,1,0] a

def R16 (w : W) : ℤ := if P0 w then 7 else if P1 w then 2 else if P2 w then 6 else if P3 w then -3 else 0
def B16 (w : W) : ℤ := if P1 w then 15 else if P2 w then -2 else 0
def Z16 (w : W) : ℤ := 16*(if OLS w then 1 else 0)+512*B16 w+R16 w
noncomputable def A16 (w : W) : ℂ := (Z16 w:ℂ)/16
def F16 (s : Fin 8)(i:Fin 4)(a:Fin 3):ℂ := if hs : s.val<4 then if i=0 then ![23*334,-3*334,0] a / 16 else if i=1 then f1 (1/334) ⟨s.val,hs⟩ a else if i=2 then f2 (1/334) ⟨s.val,hs⟩ a else f3 (1/334) ⟨s.val,hs⟩ (2*a) else MatchedLayerWitness.F 16 s i a

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy16 : OAEnergy.energy R16=236 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem actual_cp16 : CPAtMost A16 8 := by
  refine ⟨F16,?_⟩
  intro w
  rcases MatchedLayerWitness.fin3_cases (w 0) with h0|h0|h0 <;> rcases MatchedLayerWitness.fin3_cases (w 1) with h1|h1|h1 <;> rcases MatchedLayerWitness.fin3_cases (w 2) with h2|h2|h2 <;> rcases MatchedLayerWitness.fin3_cases (w 3) with h3|h3|h3 <;>
    simp [A16,Z16,indicator,OLS,B16,R16,P0,P1,P2,P3,F16,Fin.sum_univ_succ,Fin.prod_univ_succ,f1,f2,f3,MatchedLayerWitness.F,MatchedLayerWitness.delta,h0,h1,h2,h3] <;> norm_num

theorem grid_integral16 : ∀ w, (Z16 w:ℂ)=16*A16 w := by intro w; unfold A16; ring
theorem grid_identity16 : ∀ w, 16*A16 w = 16*indicator OLS w+(R16 w:ℂ)+512*(B16 w:ℂ) := by
  intro w
  rw [←grid_integral16]
  by_cases h : OLS w <;> simp [Z16,indicator,h] <;> ring

theorem exists_intermediate_d16 : IsFullOA OLS ∧ Fintype.card (Code OLS)=9 ∧ ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ), OAEnergy.energy R < 256 ∧ (∀ w, (Z w:ℂ)=16*V w) ∧ (∀ w, 16*V w=16*indicator OLS w+(R w:ℂ)+512*(B w:ℂ)) ∧ CPAtMost V 8 := by
  exact ⟨full,by simpa using card_code OLS full,A16,Z16,B16,R16,by rw [energy16]; decide,grid_integral16,grid_identity16,actual_cp16⟩


end IntermediateFixedWitness
#print axioms IntermediateFixedWitness.energy16
#print axioms IntermediateFixedWitness.actual_cp16
#print axioms IntermediateFixedWitness.exists_intermediate_d16
