import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.BigOperators.Fin
import RegularHarmonic

open Matrix Finset
open scoped BigOperators

namespace YeoRegular

variable {ι : Type*} [Fintype ι]

/-- The balanced harmonic condition characterizes constant vectors on a
connected component.  A finite nonempty component is sufficient. -/
theorem harmonic_iff_constant [Nonempty ι]
    (W : ι → ι → ℝ) (r : ℝ) (v : ι → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j = r)
    (hcol : ∀ j, ∑ i, W i j = r)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun a b => 0 < W a b ∨ 0 < W b a) i j) :
    (∀ i, ∑ j, W i j * v j = r * v i) ↔
      ∃ c, ∀ i, v i = c := by
  classical
  constructor
  · intro h
    let i₀ := Classical.choice (inferInstance : Nonempty ι)
    exact ⟨v i₀, fun i => harmonic_component_eq W r v hW hrow hcol h (hconn i i₀)⟩
  · rintro ⟨c,h⟩ i
    simp_rw [h]
    rw [← sum_mul, hrow i]

/-- For a Laplacian with constant kernel and vanishing column sums, delete
the last vertex: the remaining principal minor is nonsingular. -/
theorem principal_minor_det_ne_zero {n : ℕ}
    (L : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hcol : ∀ j, ∑ i, L i j = 0)
    (hker : ∀ v, L *ᵥ v = 0 → ∃ c : ℝ, ∀ i, v i = c) :
    (L.submatrix (Fin.castSucc : Fin n → Fin (n+1)) Fin.castSucc).det ≠ 0 := by
  classical
  let M := L.submatrix (Fin.castSucc : Fin n → Fin (n+1)) Fin.castSucc
  change M.det ≠ 0
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  let w := x-y
  have hw : M *ᵥ w = 0 := by
    dsimp [w]
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let v : Fin (n+1) → ℝ := Fin.lastCases 0 w
  have hfront (i : Fin n) : (L *ᵥ v) i.castSucc = 0 := by
    have hh := congrFun hw i
    simp [Matrix.mulVec, dotProduct, M] at hh
    change (∑ j, L i.castSucc j * v j) = 0
    rw [Fin.sum_univ_castSucc]
    simpa [v] using hh
  have hsum : ∑ i, (L *ᵥ v) i = 0 := by
    calc
      _ = ∑ j, (∑ i, L i j) * v j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_comm]
        simp_rw [← sum_mul]
      _ = 0 := by simp [hcol]
  have hlast : (L *ᵥ v) (Fin.last n) = 0 := by
    rw [Fin.sum_univ_castSucc] at hsum
    simpa [hfront] using hsum
  have hvker : L *ᵥ v = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hlast
    · exact hfront j
  obtain ⟨c,hc⟩ := hker v hvker
  have hc0 : c = 0 := by simpa [v] using (hc (Fin.last n)).symm
  apply sub_eq_zero.mp
  funext i
  have hh := hc i.castSucc
  simpa [v, w, hc0] using hh

end YeoRegular

#print axioms YeoRegular.harmonic_iff_constant
#print axioms YeoRegular.principal_minor_det_ne_zero

