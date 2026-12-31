import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic

/- Thin Gram--Schmidt in the standard real inner-product-space and Matrix
APIs: a rectangular stage, its determinant, and composition of stage
coordinates. No ambient square matrix or full-basis hypothesis. -/
open InnerProductSpace
open scoped BigOperators
namespace Cycle16.RealQR
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev Q (v : Fin r → E) := gramSchmidtNormed ℝ v
noncomputable def R (v : Fin r → E) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => inner ℝ (Q v i) (v j)

theorem upper (v : Fin r → E) : (R v).IsUpperTriangular := by
  intro i j hj
  change j < i at hj
  simp only [R,Q,gramSchmidtNormed,real_inner_smul_left,gramSchmidt_inv_triangular ℝ v hj,mul_zero]

theorem diagonal (v : Fin r → E) (h : LinearIndependent ℝ v) (i : Fin r) :
    R v i i = ‖gramSchmidt ℝ v i‖ := by
  have h0 : gramSchmidt ℝ v i ≠ 0 := gramSchmidt_ne_zero i h
  have hn : ‖gramSchmidt ℝ v i‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have hres : inner ℝ (gramSchmidt ℝ v i) (v i) = ‖gramSchmidt ℝ v i‖^2 := by
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ v i]
    rw [inner_add_right,inner_sum,real_inner_self_eq_norm_sq]
    suffices hh : ∑ k ∈ Finset.Iio i, inner ℝ (gramSchmidt ℝ v i)
      ((inner ℝ (gramSchmidt ℝ v k) (v i) / ‖gramSchmidt ℝ v k‖^2) • gramSchmidt ℝ v k) = 0 by
      simp only [RCLike.ofReal_real_eq_id,id_eq,hh,add_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [real_inner_smul_right,gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hk).ne',mul_zero]
  rw [R,Q,gramSchmidtNormed, real_inner_smul_left,hres]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  field_simp

theorem diagonal_pos (v : Fin r → E) (h : LinearIndependent ℝ v) (i : Fin r) :
    0 < R v i i := by rw [diagonal v h]; exact norm_pos_iff.mpr (gramSchmidt_ne_zero i h)

theorem diagonal_le (v : Fin r → E) (h : LinearIndependent ℝ v) (i : Fin r) :
    R v i i ≤ ‖v i‖ := by
  have hh := real_inner_le_norm (Q v i) (v i)
  simpa [R,Q, gramSchmidtNormed_unit_length i h] using hh

theorem det_coordinates (v : Fin r → E) :
    (R v).det = ∏ i, R v i i := Matrix.det_of_isUpperTriangular (upper v)

theorem det_coordinates_pos (v : Fin r → E) (h : LinearIndependent ℝ v) :
    0 < (R v).det := by
  rw [det_coordinates]
  exact Finset.prod_pos (fun i _ => diagonal_pos v h i)

/-- Orthonormal synthesis on the span only: the ambient space need not
be finite dimensional. -/
theorem synth_span (q : Fin r → E) (hq : Orthonormal ℝ q) (x : E)
    (hx : x ∈ Submodule.span ℝ (Set.range q)) :
    ∑ i, (inner ℝ (q i) x) • q i = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    simp [orthonormal_iff_ite.mp hq]
  | zero => simp
  | add x y _ _ hx hy => simp [inner_add_right, add_smul, Finset.sum_add_distrib, hx,hy]
  | smul c x _ hx => simp [real_inner_smul_right, mul_smul, ← Finset.smul_sum, hx]

theorem synth (v : Fin r → E) (h : LinearIndependent ℝ v) (j : Fin r) :
    ∑ i, R v i j • Q v i = v j := by
  apply synth_span (Q v) (gramSchmidtNormed_orthonormal h)
  rw [Q, span_gramSchmidtNormed_range (𝕜:=ℝ) v, span_gramSchmidt ℝ v]
  exact Submodule.subset_span ⟨j,rfl⟩

/-- A linear next step on a thin factorization is represented in an arbitrary
output test frame by exactly the usual product of the two coordinate matrices. -/
theorem stage_mul {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (v : Fin r → E) (h : LinearIndependent ℝ v) (F : E →ₗ[ℝ] G) (w : Fin r → G) :
    (Matrix.of (fun i j => inner ℝ (w i) (F (v j)))) =
    (Matrix.of (fun i k => inner ℝ (w i) (F (Q v k)))) * R v := by
  ext i j
  change inner ℝ (w i) (F (v j)) = ∑ k, inner ℝ (w i) (F (Q v k)) * R v k j
  calc
    _ = inner ℝ (w i) (F (∑ k, R v k j • Q v k)) := congrArg
      (fun z => inner ℝ (w i) (F z)) (synth v h j).symm
    _ = _ := by simp [map_sum,inner_sum,real_inner_smul_right,mul_comm]

theorem stage_det {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (v : Fin r → E) (h : LinearIndependent ℝ v) (F : E →ₗ[ℝ] G) (w : Fin r → G) :
    (Matrix.of (fun i j => inner ℝ (w i) (F (v j)))).det =
    (Matrix.of (fun i k => inner ℝ (w i) (F (Q v k)))).det *
    ∏ k, R v k k := by rw [stage_mul v h F w, Matrix.det_mul,det_coordinates]


/-- A nonzero measured minor itself gives the independence required by QR:
the output test frame need not be independent in the ambient space. -/
theorem independent_of_minor {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (v : Fin r → E) (F : E →ₗ[ℝ] G) (w : Fin r → G)
    (hn : (Matrix.of (fun i j => inner ℝ (w i) (F (v j)))).det ≠ 0) :
    LinearIndependent ℝ v := by
  let P : G →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi (fun i => (innerSL ℝ (w i)).toLinearMap)
  apply LinearIndependent.of_comp (P.comp F)
  exact Matrix.linearIndependent_cols_of_det_ne_zero hn

/-- Complete one-factor recursion from the sole nonzero original minor.
The transferred minor is automatically nonzero, so this step may be iterated. -/
theorem nonzero_stage {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (v : Fin r → E) (F : E →ₗ[ℝ] G) (w : Fin r → G)
    (hn : (Matrix.of (fun i j => inner ℝ (w i) (F (v j)))).det ≠ 0) :
    (Matrix.of (fun i j => inner ℝ (w i) (F (Q v j)))).det ≠ 0 ∧
    (∀ i, 0 < R v i i ∧ R v i i ≤ ‖v i‖) ∧
    (Matrix.of (fun i j => inner ℝ (w i) (F (v j)))).det =
    (Matrix.of (fun i j => inner ℝ (w i) (F (Q v j)))).det * ∏ i, R v i i := by
  have h := independent_of_minor v F w hn
  have eq := stage_det v h F w
  refine ⟨?_,fun i => ⟨diagonal_pos v h i, diagonal_le v h i⟩,eq⟩
  intro hz
  exact hn (by rw [eq,hz,zero_mul])

#print axioms independent_of_minor
#print axioms nonzero_stage

#print axioms diagonal
#print axioms diagonal_le
#print axioms det_coordinates_pos
#print axioms synth
#print axioms stage_mul
#print axioms stage_det
end Cycle16.RealQR

