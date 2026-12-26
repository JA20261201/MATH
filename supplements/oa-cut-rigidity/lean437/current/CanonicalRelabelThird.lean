import CanonicalMatchedThird
noncomputable section
open OAGeneralCuts OAGeneralRigidity OACanonicalCover OACanonicalThirdObstruction
namespace OAThirdRelabel

abbrev Symbols := Fin 4 → Equiv.Perm (Fin 3)

def relabel (s : Symbols) : W ≃ W where
  toFun w i := s i (w i)
  invFun w i := (s i).symm (w i)
  left_inv w := by funext i; exact (s i).symm_apply_apply _
  right_inv w := by funext i; exact (s i).apply_symm_apply _

theorem cp_relabel (s : Symbols) (V : Tensor 2 (Fin 3)) (r : ℕ) (cp : CPAtMost V r) :
    CPAtMost (fun w => V (relabel s w)) r := by
  obtain ⟨f,h⟩ := cp
  exact ⟨fun t i x => f t i (s i x), fun w => h (relabel s w)⟩

theorem valuation_cost_of_relabel (s : Symbols) (T : W → Prop)
    (equiv : ∀ w, T (relabel s w) ↔ TC w)
    (p d q : ℕ) [Fact p.Prime] (hd : 0 < d) (hq : 2 ≤ q)
    (hv : 0 < multiplicity p d) (hg : multiplicity p d < 2 * multiplicity p q)
    (Z B : W → ℤ) (V E : Tensor 2 (Fin 3))
    (grid : ∀ w, (Z w:ℂ) = (d:ℂ)*V w)
    (model : ∀ w, V w = indicator T w + (q:ℂ)*(B w:ℂ) + E w)
    (cp : CPAtMost V 6) : (4:ℝ) ≤ (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) := by
  let e := relabel s
  have hi (w) : indicator T (e w) = indicator TC w := by simp [e,indicator,equiv]
  have h := valuation_third_cost p d q hd hq hv hg
    (fun w => Z (e w)) (fun w => B (e w)) (fun w => V (e w)) (fun w => E (e w))
    (fun w => grid (e w)) (fun w => (model (e w)).trans (by rw [hi])) (cp_relabel s V 6 cp)
  change 4 ≤ (d:ℝ)^2 * (∑ w, Complex.normSq (E (e w))) at h
  simpa only [Equiv.sum_comp e (fun w => Complex.normSq (E w))] using h

theorem matched_cost_of_relabel (s : Symbols) (T : W → Prop)
    (equiv : ∀ w, T (relabel s w) ↔ TC w) (q : ℕ) (hq : 2 ≤ q)
    (Z B : W → ℤ) (V E : Tensor 2 (Fin 3)) (grid : ∀ w, (Z w:ℂ) = (q:ℂ)*V w)
    (model : ∀ w, V w = indicator T w + (q:ℂ)*(B w:ℂ) + E w)
    (cp : CPAtMost V 6) : (4:ℝ) ≤ (q:ℝ)^2 * (∑ w, Complex.normSq (E w)) := by
  let e := relabel s
  have hi (w) : indicator T (e w) = indicator TC w := by simp [e,indicator,equiv]
  have h := matched_third_cost q hq
    (fun w => Z (e w)) (fun w => B (e w)) (fun w => V (e w)) (fun w => E (e w))
    (fun w => grid (e w)) (fun w => (model (e w)).trans (by rw [hi])) (cp_relabel s V 6 cp)
  change 4 ≤ (q:ℝ)^2 * (∑ w, Complex.normSq (E (e w))) at h
  simpa only [Equiv.sum_comp e (fun w => Complex.normSq (E w))] using h

/-- The conventional support (a,b,a+b,a+2b) is just the canonical support
with symbols 1 and 2 exchanged in its last coordinate. -/
def OLS3 (w : W) : Prop := w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2*w 1
instance (w : W) : Decidable (OLS3 w) := inferInstanceAs (Decidable (_ ∧ _))
def lastSign : Symbols := fun i => if i = 3 then Equiv.swap (1 : Fin 3) 2 else Equiv.refl _

set_option maxRecDepth 80000 in
theorem ols3_equiv : ∀ w : W, OLS3 (relabel lastSign w) ↔ TC w := by decide

theorem ols3_matched_cost (q : ℕ) (hq : 2 ≤ q)
    (Z B : W → ℤ) (V E : Tensor 2 (Fin 3)) (grid : ∀ w, (Z w:ℂ) = (q:ℂ)*V w)
    (model : ∀ w, V w = indicator OLS3 w + (q:ℂ)*(B w:ℂ) + E w)
    (cp : CPAtMost V 6) : (4:ℝ) ≤ (q:ℝ)^2 * (∑ w, Complex.normSq (E w)) :=
  matched_cost_of_relabel lastSign OLS3 ols3_equiv q hq Z B V E grid model cp
theorem ols3_valuation_cost (p d q : ℕ) [Fact p.Prime] (hd : 0 < d) (hq : 2 ≤ q)
    (hv : 0 < multiplicity p d) (hg : multiplicity p d < 2 * multiplicity p q)
    (Z B : W → ℤ) (V E : Tensor 2 (Fin 3))
    (grid : ∀ w, (Z w:ℂ) = (d:ℂ)*V w)
    (model : ∀ w, V w = indicator OLS3 w + (q:ℂ)*(B w:ℂ) + E w)
    (cp : CPAtMost V 6) : (4:ℝ) ≤ (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) :=
  valuation_cost_of_relabel lastSign OLS3 ols3_equiv p d q hd hq hv hg Z B V E grid model cp

#print axioms cp_relabel
#print axioms ols3_matched_cost
#print axioms ols3_valuation_cost
end OAThirdRelabel
