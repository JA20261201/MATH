import CanonicalMatchedThird
import OA11Universal

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity OACanonicalCover
namespace OAMatchedFourBridge
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

private def addr (w : W) : Nat :=
  27*(w 0).val + 9*(w 1).val + 3*(w 2).val + (w 3).val

private theorem target_correct :
    ∀ w : W, OA11Universal.target (w 0).val (w 1).val (w 2).val (w 3).val =
        if TC w then (1:ℤ) else 0 := by decide

private theorem residual_energy :
    OAEnergy.energy (fun w : W => OA11Universal.residual (addr w)) = 4 := by decide

def Costs (q : ℕ) : Set ℝ :=
  { c | ∃ (Z B : W → ℤ) (V E : Tensor 2 (Fin 3)),
      (∀ w, (Z w:ℂ) = (q:ℂ)*V w) ∧
      (∀ w, V w = indicator TC w + (q:ℂ)*(B w:ℂ) + E w) ∧
      CPAtMost V 6 ∧ c = (q:ℝ)^2 * (∑ w, Complex.normSq (E w)) }

/-- For the canonical array and each matched integer precision q ≥ 2, four
    is the attained least energy among all ordinary complex six-product competitors. -/
theorem exact_matched_cost (q : ℕ) (hq : 2 ≤ q) : IsLeast (Costs q) 4 := by
  classical
  constructor
  · change ∃ (Z B : W → ℤ) (V E : Tensor 2 (Fin 3)), _ at ⊢
    let d : ℤ := q
    have hd : 2 ≤ d := by dsimp only [d]; exact_mod_cast hq
    have hqne : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    let Z : W → ℤ := fun w => OA11Universal.Z d (w 0) (w 1) (w 2) (w 3)
    let B : W → ℤ := fun w => OA11Universal.finalLift d (w 0).val (w 1).val (w 2).val (w 3).val
    let R : W → ℤ := fun w => OA11Universal.residual (addr w)
    let V : Tensor 2 (Fin 3) := fun w => (((1/(d:ℚ))*(Z w:ℚ):ℚ):ℂ)
    let E : Tensor 2 (Fin 3) := fun w => (R w:ℂ)/(q:ℂ)
    have hv (w : W) : V w = (Z w:ℂ)/(q:ℂ) := by
      dsimp only [V,d]
      push_cast
      ring
    have hz (w : W) : Z w = d*(if TC w then 1 else 0) + R w + d^2*B w := by
      simp only [Z,B,R,addr,OA11Universal.Z,target_correct]
    have grid (w : W) : (Z w:ℂ) = (q:ℂ)*V w := by
      rw [hv]
      field_simp
    have model (w : W) : V w = indicator TC w+(q:ℂ)*(B w:ℂ)+E w := by
      rw [hv,hz]
      by_cases ht : TC w <;> simp [indicator,ht,E] <;>
        simp only [d,Int.cast_natCast] <;>
        field_simp <;> ring
    obtain ⟨f,hf⟩ := OA11Universal.rational_normalized d hd
    have cp : CPAtMost V 6 := by
      refine ⟨fun i j x => (f i j x : ℂ),?_⟩
      intro w
      have he := congrArg (fun r : ℚ => (r:ℂ)) (hf (w 0) (w 1) (w 2) (w 3))
      change V w = ((OA11Universal.six
         (fun i => f i 0 (w 0) * f i 1 (w 1) * f i 2 (w 2) * f i 3 (w 3)):ℚ):ℂ) at he
      simpa [OA11Universal.six,Fin.sum_univ_succ,Fin.prod_univ_succ,add_assoc,mul_assoc] using he
    have hscale (w : W) : (R w:ℂ) = (d:ℂ)*E w := by
      simp only [d,Int.cast_natCast,E]
      field_simp
    have he := OAEnergy.energy_eq_scaled R E d hscale
    have henergy : OAEnergy.energy R = 4 := residual_energy
    rw [henergy] at he
    exact ⟨Z,B,V,E,grid,model,cp,by simpa [d] using he⟩
  · intro c hc
    obtain ⟨Z,B,V,E,grid,model,cp,he⟩ := hc
    rw [he]
    exact OACanonicalThirdObstruction.matched_third_cost q hq Z B V E grid model cp

#print axioms exact_matched_cost
end OAMatchedFourBridge

