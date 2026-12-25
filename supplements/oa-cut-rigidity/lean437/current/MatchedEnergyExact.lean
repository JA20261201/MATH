import FourierMatchedWitness
import GeneralEnergyLower

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity OLS3Application
namespace MatchedEnergyExact

def FeasibleEnergy (d : ℤ) (r E : ℕ) : Prop :=
  ∃ (V : Tensor 2 (Fin 3)) (Z B R : W → ℤ), OAEnergy.energy R = E ∧
    (∀ w, (Z w:ℂ) = (d:ℂ)*V w) ∧
    (∀ w, (d:ℂ)*V w = (d:ℂ)*indicator OLS w + (R w:ℂ) + ((d*d:ℤ):ℂ)*(B w:ℂ)) ∧
    CPAtMost V r

theorem lower (d : ℤ) (hd : 2 ≤ d) (r E : ℕ) (h : FeasibleEnergy d r E) : 9 ≤ r + E := by
  rcases h with ⟨V,Z,B,R,hE,hZ,hV,hcp⟩
  let c : Cut 2 := ⟨{0,1},by decide⟩
  have hL := GeneralEnergyLower.rank_add_energy (determines full) c (by omega : 0<d) hd B R V hV r hcp
  rw [card_code OLS full,hE] at hL
  simpa using hL

theorem matched_one_exact (d : ℤ) (hd : 2 ≤ d) : IsLeast {E : ℕ | FeasibleEnergy d 8 E} 1 := by
  constructor
  · exact (FourierMatchedWitness.exists_one d hd).2.2
  · intro E h
    have hL := lower d hd 8 E h
    omega

theorem matched_two_exact (d : ℤ) (hd : 2 ≤ d) : IsLeast {E : ℕ | FeasibleEnergy d 7 E} 2 := by
  constructor
  · exact (FourierMatchedWitness.exists_two d hd).2.2
  · intro E h
    have hL := lower d hd 7 E h
    omega

end MatchedEnergyExact
#print axioms MatchedEnergyExact.lower
#print axioms MatchedEnergyExact.matched_one_exact
#print axioms MatchedEnergyExact.matched_two_exact
