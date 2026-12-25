import OLS3Application
import HighDistanceWitness

/-! A concrete 8-term actual complex CP decomposition for the ternary full OA,
with matched composite denominator and correction modulus 6, integer energy 13<36. -/
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity
namespace CompositeMatchedWitness
open OLS3Application

def remWord (t : Fin 8) : W :=
  match t.val with
  | 1 => ![0,2,2,1]
  | 2 => ![1,0,1,1]
  | 3 => ![1,1,2,0]
  | 4 => ![1,2,0,2]
  | 5 => ![2,0,2,2]
  | 6 => ![2,1,0,1]
  | _ => ![2,2,1,0]

def v : W := ![0,1,1,2]

def scaledFactor (t : Fin 8) (i : Fin 4) (a : Fin 3) : ℤ :=
  if t = 0 then
    if i = 0 then if a = 0 then 1 else 0
    else if a = 0 then if i = 1 then 16 else 4 else if a = v i then 9 else 0
  else if a = remWord t i then if i = 0 then 6 else 1 else 0

def Z (w : W) : ℤ :=
  ∑ t : Fin 8, ∏ i : Fin 4, scaledFactor t i (w i)

def R (w : W) : ℤ :=
  if w = ![0,0,0,0] then -2 else if w = v then 3 else 0

def B (w : W) : ℤ :=
  (Z w - (if OLS w then 6 else 0) - R w) / 36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grid_identity : ∀ w : W, Z w = (if OLS w then 6 else 0) + 36 * B w + R w := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy_eq : OAEnergy.energy R = 13 := by
  decide

noncomputable def A : Tensor 2 (Fin 3) := fun w => (Z w : ℂ) / 6

/-- The actual CP factors for any finite integer sum of eight products,
with the scalar denominator absorbed in the first mode. -/
theorem cp_product_div (F : Fin 8 → Fin 4 → Fin 3 → ℤ) (d : ℤ) :
    CPAtMost (fun w : W => ((∑ t : Fin 8, ∏ i : Fin 4, F t i (w i) : ℤ) : ℂ) / (d : ℂ)) 8 := by
  refine ⟨fun t i a => ((F t i a:ℤ):ℂ)/(if i=0 then (d:ℂ) else 1),?_⟩
  intro w
  simp only [Int.cast_sum,Int.cast_prod,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  have hd : (∏ i : Fin 4, (if i = 0 then (d : ℂ) else 1)) = d := by
    rw [Fin.prod_univ_succ]
    simp
  rw [hd]

theorem actual_cp : CPAtMost A 8 := cp_product_div scaledFactor 6

theorem grid_integral : ∀ w, (Z w:ℂ) = (6:ℂ) * A w := by
  intro w
  unfold A
  ring

theorem scaled_identity :
    ∀ w, (6:ℂ) * A w = 6 * indicator OLS w + ((R w:ℤ):ℂ) + 36 * ((B w:ℤ):ℂ) := by
  intro w
  rw [← grid_integral]
  have h := grid_identity w
  by_cases hw : OLS w
  · simp only [hw,ite_true] at h
    simp only [indicator,hw,ite_true]
    exact_mod_cast (by omega : Z w = 6*1+R w+36*B w)
  · simp only [hw,ite_false] at h
    simp only [indicator,hw,ite_false]
    exact_mod_cast (by omega : Z w = 6*0+R w+36*B w)

/-- A concrete 8-term witness on the actual 9-word full OA, not a
flattening candidate. The denominator and correction are both 6. -/
theorem exists_rank_eight_energy_thirteen :
    IsFullOA OLS ∧ Fintype.card (Code OLS) = 9 ∧
      ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ),
        OAEnergy.energy R = 13 ∧
        (∀ w, (Z w:ℂ) = (6:ℂ) * V w) ∧
        (∀ w, (6:ℂ) * V w = 6*indicator OLS w + (R w:ℂ) + 36*(B w:ℂ)) ∧
        CPAtMost V 8 := by
  exact ⟨full,by simpa using card_code OLS full,A,Z,B,R,energy_eq,grid_integral,scaled_identity,actual_cp⟩

/-! A second, stronger-correction composite example: d=28, Q=56. -/
def scaledFactorStrong (t : Fin 8) (i : Fin 4) (a : Fin 3) : ℤ :=
  if t = 0 then
    if i = 0 then if a = 0 then 1 else 0
    else if a = 0 then if i = 1 then 1248 else 32 else if a = v i then 49 else 0
  else if a = remWord t i then if i = 0 then 28 else 1 else 0

def ZStrong (w : W) : ℤ :=
  ∑ t : Fin 8, ∏ i : Fin 4, scaledFactorStrong t i (w i)

def RStrong (w : W) : ℤ :=
  if w = ![0,0,0,0] then 4 else if w = v then 21 else 0

def BStrong (w : W) : ℤ :=
  (ZStrong w - (if OLS w then 28 else 0) - RStrong w) / 1568

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grid_identity_strong : ∀ w : W, ZStrong w =
    (if OLS w then 28 else 0) + 1568 * BStrong w + RStrong w := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy_eq_strong : OAEnergy.energy RStrong = 457 := by
  decide

noncomputable def AStrong : Tensor 2 (Fin 3) := fun w => (ZStrong w : ℂ) / 28

theorem actual_cp_strong : CPAtMost AStrong 8 := cp_product_div scaledFactorStrong 28

theorem grid_integral_strong : ∀ w, (ZStrong w:ℂ) = (28:ℂ) * AStrong w := by
  intro w
  unfold AStrong
  ring

theorem scaled_identity_strong :
    ∀ w, (28:ℂ) * AStrong w = 28 * indicator OLS w + ((RStrong w:ℤ):ℂ) +
      1568 * ((BStrong w:ℤ):ℂ) := by
  intro w
  rw [← grid_integral_strong]
  have h := grid_identity_strong w
  by_cases hw : OLS w
  · simp only [hw,ite_true] at h
    simp only [indicator,hw,ite_true]
    exact_mod_cast (by omega : ZStrong w = 28*1+RStrong w+1568*BStrong w)
  · simp only [hw,ite_false] at h
    simp only [indicator,hw,ite_false]
    exact_mod_cast (by omega : ZStrong w = 28*0+RStrong w+1568*BStrong w)

/-- Actual integral grid and complex CP witness at Q=2d, with composite d. -/
theorem exists_rank_eight_energy_457 :
    IsFullOA OLS ∧ Fintype.card (Code OLS) = 9 ∧
      ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ),
        OAEnergy.energy R = 457 ∧
        (∀ w, (Z w:ℂ) = (28:ℂ) * V w) ∧
        (∀ w, (28:ℂ) * V w = 28*indicator OLS w + (R w:ℂ) + 1568*(B w:ℂ)) ∧
        CPAtMost V 8 := by
  exact ⟨full,by simpa using card_code OLS full,AStrong,ZStrong,BStrong,RStrong,
    energy_eq_strong,grid_integral_strong,scaled_identity_strong,actual_cp_strong⟩

end CompositeMatchedWitness

#print axioms CompositeMatchedWitness.grid_identity
#print axioms CompositeMatchedWitness.energy_eq
#print axioms CompositeMatchedWitness.actual_cp
#print axioms CompositeMatchedWitness.exists_rank_eight_energy_thirteen

#print axioms CompositeMatchedWitness.exists_rank_eight_energy_457
