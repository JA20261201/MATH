import TernaryMatrixBridge

/- A rank-four factorization over an arbitrary characteristic-zero commutative
   ring cannot realize the admitted arithmetic lift. The proof uses a genuine
   integer nonzero minor and pads the two rectangular factors to square ones.
   No border-topological claim is made inside Lean. -/
namespace TernaryCut
open Finset BigOperators Matrix

theorem four_factor_five_minor_zero {K : Type*} [CommRing K]
    (U : Matrix (Fin 9) (Fin 4) K) (V : Matrix (Fin 4) (Fin 9) K)
    (r c : Fin 5 → Fin 9) :
    ((U*V).submatrix r c).det = 0 := by
  let P : Matrix (Fin 5) (Fin 5) K :=
    Matrix.of fun i j => Fin.lastCases 0 (fun k => U (r i) k) j
  let Q : Matrix (Fin 5) (Fin 5) K :=
    Matrix.of fun i j => Fin.lastCases 0 (fun k => V k (c j)) i
  have hpq : P*Q = (U*V).submatrix r c := by
    ext i j
    simp only [P,Q,Matrix.mul_apply,Matrix.of_apply,Matrix.submatrix_apply,Fin.sum_univ_castSucc,Fin.lastCases_castSucc,Fin.lastCases_last,zero_mul,add_zero]
  have hp : P.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (Fin.last 4) (by
    intro i
    simp only [P,Matrix.of_apply,Fin.lastCases_last])
  rw [← hpq,Matrix.det_mul,hp,zero_mul]

theorem ternary_lift_no_four_factorization {K : Type*} [CommRing K] [CharZero K]
    (M B : Mat9) (he : energy M ≤ 9)
    (U : Matrix (Fin 9) (Fin 4) K) (V : Matrix (Fin 4) (Fin 9) K) :
    (lift3 M B).map (Int.castRingHom K) ≠ U*V := by
  intro h
  obtain ⟨r,c,hn⟩ := ternary_five_minor_nonzero M B he
  let f := Int.castRingHom K
  have hh := f.map_det_submatrix (lift3 M B) r c
  rw [h,four_factor_five_minor_zero U V r c] at hh
  exact hn (Int.cast_eq_zero.mp hh)

/-- The entrywise four-product formulation of a CP decomposition, after an
    arbitrary balanced row/column coordinate grouping. -/
theorem ternary_lift_no_four_products {K : Type*} [CommRing K] [CharZero K]
    (M B : Mat9) (he : energy M ≤ 9)
    (a b c d : Fin 4 → Fin 3 → K)
    (i₁ i₂ j₁ j₂ : Fin 9 → Fin 3) :
    ¬ (∀ i j, ((lift3 M B i j : ℤ) : K) =
      ∑ q : Fin 4, (a q (i₁ i) * b q (i₂ i)) * (c q (j₁ j) * d q (j₂ j))) := by
  intro h
  let U : Matrix (Fin 9) (Fin 4) K :=
    Matrix.of fun i q => a q (i₁ i) * b q (i₂ i)
  let V : Matrix (Fin 4) (Fin 9) K :=
    Matrix.of fun q j => c q (j₁ j) * d q (j₂ j)
  apply ternary_lift_no_four_factorization M B he U V
  ext i j
  simpa [U,V,Matrix.mul_apply] using h i j

#print axioms ternary_lift_no_four_products
#print axioms four_factor_five_minor_zero
#print axioms ternary_lift_no_four_factorization
end TernaryCut
