import TensorCleanGraph
import GraphCoefficient
noncomputable section
open OAGeneralCuts OAGeneralRigidity Matrix Module Submodule
open scoped Matrix
namespace OA9Third.TensorCleanGraph
variable {k : ℕ} {α : Type*} [Fintype α] {T : Word k α → Prop}
  [Fintype (Code T)] [DecidableEq (Code T)]

/-- For an actual rational fibre whose complexification lies in the original
tensor's pair space, every forbidden value is Q times an explicit sum of
allowed values with p-integral coefficients congruent to the correction. -/
theorem actual_fiber (D : ProjectionInjective T) (c : Cut k) (n : Fintype.card (Code T) = 9)
    {d Q : ℤ} (hd : d ≠ 0) (p : ℕ) [Fact p.Prime] (hQ : (p:ℤ) ∣ Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3)
    (h : Code T → ℚ)
    (hh : (fun t => (h t : ℂ)) ∈ span ℂ (Set.range (flat c T V).row)) :
    let G := good (T:=T) c R
    let r : G → Code T := Subtype.val
    let b : {t // t ∉ G} → Code T := Subtype.val
    let B₀ := intFlat c T B
    let a := GraphCoefficient.coef Q (B₀.submatrix r r) (B₀.submatrix r b)
    (∀ t, h (b t) = (Q:ℚ) * ∑ x, a x t * h (r x)) ∧
    ∀ x t, padicNorm p (a x t) ≤ 1 ∧
      padicNorm p (a x t - (B₀ (r x) (b t):ℚ)) ≤ padicNorm p (Q:ℚ) := by
  classical
  let G := good (T:=T) c R
  let r : G → Code T := Subtype.val
  let b : {t // t ∉ G} → Code T := Subtype.val
  let B₀ := intFlat c T B
  let a := GraphCoefficient.coef Q (B₀.submatrix r r) (B₀.submatrix r b)
  constructor
  · intro t
    have e := actual_graph D c n hd p hQ B R V model cp low _ hh
    change (fun x => (h (b x):ℂ)) = ((fun x => (h (r x):ℂ)) ᵥ*
      (1 + (Q:ℂ) • (B₀.submatrix r r).map (Int.castRingHom ℂ))⁻¹) ᵥ*
      ((Q:ℂ) • (B₀.submatrix r b).map (Int.castRingHom ℂ)) at e
    rw [Matrix.vecMul_vecMul, Matrix.mul_smul, GraphCoefficient.as_inverse] at e
    have et := congrFun e t
    change (h (b t):ℂ) = ∑ x : G, (h (r x):ℂ) * ((Q:ℂ) * (a x t:ℂ)) at et
    have et' : (h (b t):ℂ) = (Q:ℂ) * ∑ x, (a x t:ℂ) * (h (r x):ℂ) := by
      rw [et,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    change h (b t) = (Q:ℚ) * ∑ x, a x t * h (r x)
    exact_mod_cast et'
  · intro x t
    exact GraphCoefficient.norm_bounds p Q hQ _ _ x t

theorem actual_fiber_complex (D : ProjectionInjective T) (c : Cut k) (n : Fintype.card (Code T) = 9)
    {d Q : ℤ} (hd : d ≠ 0) (p : ℕ) [Fact p.Prime] (hQ : (p:ℤ) ∣ Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3)
    (h : Code T → ℂ)
    (hh : h ∈ span ℂ (Set.range (flat c T V).row)) :
    let G := good (T:=T) c R
    let r : G → Code T := Subtype.val
    let b : {t // t ∉ G} → Code T := Subtype.val
    let B₀ := intFlat c T B
    let a := GraphCoefficient.coef Q (B₀.submatrix r r) (B₀.submatrix r b)
    (∀ t, h (b t) = (Q:ℂ) * ∑ x, (a x t:ℂ) * h (r x)) ∧
    ∀ x t, padicNorm p (a x t) ≤ 1 ∧
      padicNorm p (a x t - (B₀ (r x) (b t):ℚ)) ≤ padicNorm p (Q:ℚ) := by
  classical
  let G := good (T:=T) c R
  let r : G → Code T := Subtype.val
  let b : {t // t ∉ G} → Code T := Subtype.val
  let B₀ := intFlat c T B
  let a := GraphCoefficient.coef Q (B₀.submatrix r r) (B₀.submatrix r b)
  constructor
  · intro t
    have e := actual_graph D c n hd p hQ B R V model cp low _ hh
    change (fun x => (h (b x):ℂ)) = ((fun x => (h (r x):ℂ)) ᵥ*
      (1 + (Q:ℂ) • (B₀.submatrix r r).map (Int.castRingHom ℂ))⁻¹) ᵥ*
      ((Q:ℂ) • (B₀.submatrix r b).map (Int.castRingHom ℂ)) at e
    rw [Matrix.vecMul_vecMul, Matrix.mul_smul, GraphCoefficient.as_inverse] at e
    have et := congrFun e t
    change (h (b t):ℂ) = ∑ x : G, (h (r x):ℂ) * ((Q:ℂ) * (a x t:ℂ)) at et
    have et' : (h (b t):ℂ) = (Q:ℂ) * ∑ x, (a x t:ℂ) * (h (r x):ℂ) := by
      rw [et,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    change h (b t) = (Q:ℂ) * ∑ x, (a x t:ℂ) * h (r x)
    exact et'
  · intro x t
    exact GraphCoefficient.norm_bounds p Q hQ _ _ x t

#print axioms actual_fiber_complex
#print axioms actual_fiber
end OA9Third.TensorCleanGraph
