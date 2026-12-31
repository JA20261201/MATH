import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section
open Matrix Module Submodule
open scoped Matrix
namespace OA9Third.CleanRowGraph
variable {K : Type*} [Field K]
variable {i j k f : Type*} [Fintype i] [Fintype j] [Fintype k] [DecidableEq k]

/-- Genuine row space of a cut: a full-size clean minor exhausts the rank
budget, so the other coordinates are determined by the clean coordinates. -/
theorem coordinates (M : Matrix i j K) (r : k → i) (l : k → j) (b : f → j)
    (hr : M.rank ≤ Fintype.card k)
    (hu : IsUnit (M.submatrix r l).det) (h : j → K)
    (hh : h ∈ span K (Set.range M.row)) :
    h ∘ b = ((h ∘ l) ᵥ* (M.submatrix r l)⁻¹) ᵥ* M.submatrix r b := by
  classical
  let C := M.submatrix r id
  have hle : span K (Set.range C.row) ≤ span K (Set.range M.row) := by
    apply span_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨r x,rfl⟩
  have hminor : (M.submatrix r l).rank = Fintype.card k :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  have hdim : (M.submatrix r l).rank ≤ C.rank := C.rank_submatrix_le id l
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [M.finrank_span_range_row,C.finrank_span_range_row]
    exact hr.trans (hminor.ge.trans hdim))
  rw [← heq, ← range_vecMulLinear] at hh
  obtain ⟨v, rfl⟩ := hh
  change v ᵥ* M.submatrix r b =
    ((v ᵥ* M.submatrix r l) ᵥ* (M.submatrix r l)⁻¹) ᵥ* M.submatrix r b
  rw [Matrix.vecMul_vecMul v (M.submatrix r l) (M.submatrix r l)⁻¹, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]

/-- Equations of the normalized cut M=(dA)/d on clean rows: the allowed
block is I+QB_LL and the forbidden block is QB_LF. There is no assumption
about the values of polluted rows, only the rank of the full matrix. -/
theorem normalized_graph (M : Matrix i j K) (r : k → i) (l : k → j) (b : f → j)
    (Q : K) (BLL : Matrix k k K) (BLF : Matrix k f K)
    (hl : M.submatrix r l = 1 + Q • BLL) (hb : M.submatrix r b = Q • BLF)
    (hr : M.rank ≤ Fintype.card k) (hu : IsUnit (1 + Q • BLL).det)
    (h : j → K) (hh : h ∈ span K (Set.range M.row)) :
    h ∘ b = ((h ∘ l) ᵥ* (1 + Q • BLL)⁻¹) ᵥ* (Q • BLF) := by
  rw [← hl] at hu
  simpa only [hl,hb] using coordinates M r l b hr hu h hh

/-- Both the determinant denominator and adjugate numerator have the correct
residue for *every* reduction killing Q. A reduction into a nonzero ring
therefore also certifies that the determinant is nonzero. -/
theorem clean_minor_residues {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (q : R) (hq : π q = 0) (B : Matrix k k R) :
    π (1 + q • B).det = 1 ∧ π.mapMatrix (1 + q • B).adjugate = 1 := by
  classical
  have he : π.mapMatrix (1 + q • B) = 1 := by
    ext x y
    by_cases h : x = y <;>
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply, h, hq,
        Matrix.smul_apply, smul_eq_mul]
  rw [π.map_det, π.map_adjugate, he, Matrix.det_one, Matrix.adjugate_one]
  exact ⟨rfl,rfl⟩

/-- The integer numerator of the forbidden-column coefficient has residue
B_LF, while its common denominator has residue one. -/
theorem numerator_residue {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (q : R) (hq : π q = 0) (B : Matrix k k R) (T : Matrix k f R) :
    ((1 + q • B).adjugate * T).map π = T.map π := by
  have he := (clean_minor_residues π q hq B).2
  change (1 + q • B).adjugate.map π = 1 at he
  rw [Matrix.map_mul, he, Matrix.one_mul]

/-- In particular, no invertibility premise is needed for normalized
rational cuts with integer correction and any nontrivial reduction killing Q.
A clean selector can be the complement of the three exceptional rows. -/
theorem original_cut {S : Type*} [CommRing S] [Nontrivial S] [DecidableEq i]
    (π : ℤ →+* S) (Q : ℤ) (hq : π Q = 0)
    (B : Matrix i i ℤ) (M : Matrix i i ℚ) (l : k ↪ i) (b : f → i)
    (disjoint : ∀ a t, l a ≠ b t)
    (clean : ∀ a t, M (l a) t = (if l a = t then 1 else 0) + (Q : ℚ) * B (l a) t)
    (hr : M.rank ≤ Fintype.card k)
    (h : i → ℚ) (hh : h ∈ span ℚ (Set.range M.row)) :
    h ∘ b = ((h ∘ l) ᵥ* (1 + (Q : ℚ) • (B.submatrix l l).map (Int.castRingHom ℚ))⁻¹)
        ᵥ* ((Q : ℚ) • (B.submatrix l b).map (Int.castRingHom ℚ)) := by
  classical
  let N : Matrix k k ℤ := 1 + Q • B.submatrix l l
  have hdet : N.det ≠ 0 := by
    intro hz
    have e := (clean_minor_residues π Q hq (B.submatrix l l)).1
    change π N.det = 1 at e
    rw [hz,map_zero] at e
    exact zero_ne_one e
  have hmap : (Int.castRingHom ℚ).mapMatrix N =
      1 + (Q : ℚ) • (B.submatrix l l).map (Int.castRingHom ℚ) := by
    ext a t
    change (( (1 : Matrix k k ℤ) a t + Q * B (l a) (l t) : ℤ) : ℚ) =
      (1 : Matrix k k ℚ) a t + (Q : ℚ) * (B (l a) (l t) : ℚ)
    by_cases he : a = t <;> simp [Matrix.one_apply,he]
  have hu : IsUnit ((Int.castRingHom ℚ).mapMatrix N).det := by
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hdet
  rw [hmap] at hu
  apply normalized_graph M l l b (Q : ℚ) _ _ ?_ ?_ hr hu h hh
  · ext a t
    simpa [Matrix.submatrix_apply,Matrix.one_apply,Matrix.map_apply,Matrix.smul_apply,
      smul_eq_mul,EmbeddingLike.apply_eq_iff_eq] using clean a (l t)
  · ext a t
    simpa [Matrix.submatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      disjoint] using clean a (b t)

/-- Source-model variant: dA=dI+dQB+R. Only the restriction of the
integer residual to the allowed rows needs to vanish. The polluted rows
are otherwise unrestricted and need not satisfy sign conditions. -/
theorem integral_residual_cut {S : Type*} [CommRing S] [Nontrivial S] [DecidableEq i]
    (π : ℤ →+* S) (d Q : ℤ) (hd : d ≠ 0) (hq : π Q = 0)
    (B R : Matrix i i ℤ) (A : Matrix i i ℚ) (l : k ↪ i) (b : f → i)
    (disjoint : ∀ a t, l a ≠ b t)
    (model : ∀ x y, (d : ℚ) * A x y =
      (d : ℚ) * ((if x = y then 1 else 0) + (Q : ℚ) * B x y) + (R x y : ℚ))
    (clean : ∀ a t, R (l a) t = 0)
    (hr : A.rank ≤ Fintype.card k)
    (h : i → ℚ) (hh : h ∈ span ℚ (Set.range A.row)) :
    h ∘ b = ((h ∘ l) ᵥ* (1 + (Q : ℚ) • (B.submatrix l l).map (Int.castRingHom ℚ))⁻¹)
        ᵥ* ((Q : ℚ) • (B.submatrix l b).map (Int.castRingHom ℚ)) := by
  refine original_cut π Q hq B A l b disjoint ?_ hr h hh
  intro a t
  have he := model (l a) t
  rw [clean,Int.cast_zero,add_zero] at he
  exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hd) he

#print axioms integral_residual_cut
#print axioms numerator_residue
#print axioms original_cut
#print axioms clean_minor_residues
#print axioms coordinates
#print axioms normalized_graph
end OA9Third.CleanRowGraph
