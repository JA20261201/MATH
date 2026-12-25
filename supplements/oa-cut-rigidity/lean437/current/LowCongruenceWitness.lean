import OLS3Application
import HighDistanceWitness

/-! A concrete 8-term actual complex CP decomposition for the ternary full OA,
with grid denominator 8, correction modulus 2 and integer energy 40<64. -/
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity
namespace LowCongruenceWitness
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
    if i = 0 then if a = 0 then 5 else 0
    else if a = 0 then 1 else if a = v i then 3 else 0
  else if a = remWord t i then if i = 0 then 8 else 1 else 0

def Z (w : W) : ℤ :=
  ∑ t : Fin 8, ∏ i : Fin 4, scaledFactor t i (w i)

def inCube (w : W) : Bool :=
  decide (w 0 = 0 ∧ (w 1 = 0 ∨ w 1 = 1) ∧
      (w 2 = 0 ∨ w 2 = 1) ∧ (w 3 = 0 ∨ w 3 = 2))

def cubeWeight (w : W) : ℕ :=
  (if w 1 = 1 then 1 else 0) +
  (if w 2 = 1 then 1 else 0) +
  (if w 3 = 2 then 1 else 0)

def R (w : W) : ℤ :=
  if inCube w then
    if cubeWeight w = 0 ∨ cubeWeight w = 2 then -3 else -1
  else 0

def B (w : W) : ℤ :=
  (Z w - (if OLS w then 8 else 0) - R w) / 16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem grid_identity : ∀ w : W, Z w = (if OLS w then 8 else 0) + 16 * B w + R w := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy_eq : OAEnergy.energy R = 40 := by
  decide

noncomputable def A : Tensor 2 (Fin 3) := fun w => (Z w : ℂ) / 8

theorem actual_cp : CPAtMost A 8 := by
  refine ⟨fun t i a => ((scaledFactor t i a:ℤ):ℂ)/(if i=0 then 8 else 1),?_⟩
  intro w
  unfold A Z
  simp only [Int.cast_sum,Int.cast_prod,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  have hd : (∏ i : Fin 4, (if i = 0 then 8 else 1 : ℂ)) = 8 := by
    rw [Fin.prod_univ_succ]
    simp
  rw [hd]

theorem grid_integral : ∀ w, (Z w:ℂ) = (8:ℂ) * A w := by
  intro w
  unfold A
  ring

theorem scaled_identity :
    ∀ w, (8:ℂ) * A w = 8 * indicator OLS w + ((R w:ℤ):ℂ) + 16 * ((B w:ℤ):ℂ) := by
  intro w
  rw [← grid_integral]
  have h := grid_identity w
  by_cases hw : OLS w
  · simp only [hw,ite_true] at h
    simp only [indicator,hw,ite_true]
    exact_mod_cast (by omega : Z w = 8*1+R w+16*B w)
  · simp only [hw,ite_false] at h
    simp only [indicator,hw,ite_false]
    exact_mod_cast (by omega : Z w = 8*0+R w+16*B w)

/-- A concrete 8-term witness on the actual 9-word full OA, not a
flattening candidate. The denominator and correction are 8 and 2. -/
theorem exists_rank_eight_energy_forty :
    IsFullOA OLS ∧ Fintype.card (Code OLS) = 9 ∧
      ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ),
        OAEnergy.energy R = 40 ∧
        (∀ w, (Z w:ℂ) = (8:ℂ) * V w) ∧
        (∀ w, (8:ℂ) * V w = 8*indicator OLS w + (R w:ℂ) + 16*(B w:ℂ)) ∧
        CPAtMost V 8 := by
  exact ⟨full,by simpa using card_code OLS full,A,Z,B,R,energy_eq,grid_integral,scaled_identity,actual_cp⟩

end LowCongruenceWitness

#print axioms LowCongruenceWitness.grid_identity
#print axioms LowCongruenceWitness.energy_eq
#print axioms LowCongruenceWitness.actual_cp
#print axioms LowCongruenceWitness.exists_rank_eight_energy_forty
