import Cycle16SmithMinorBridge
namespace Cycle16.MinorExistence
open scoped BigOperators
variable {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
theorem det_expand (P : Matrix N M ℤ) (Q : Matrix M N ℤ) :
    (P*Q).det = ∑ f : N → M, (P.submatrix id f).det * ∏ i, Q (f i) i := by
  classical
  calc
    _ = ∑ f : N → M, ∑ σ : Equiv.Perm N, (Equiv.Perm.sign σ : ℤ) *
        ∏ i, P (σ i) (f i) * Q (f i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum,
        Fintype.piFinset_univ]
      rw [Finset.sum_comm]; simp
    _ = _ := by
      apply Finset.sum_congr rfl; intro f _
      simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq, Finset.sum_mul,
        Finset.prod_mul_distrib, mul_assoc]; simp

theorem extract (P : Matrix N M ℤ) (Q : Matrix M N ℤ) (h : (P*Q).det ≠ 0) :
    ∃ f : N → M, (P.submatrix id f).det ≠ 0 := by
  classical
  by_contra! hh
  apply h; rw [det_expand]; simp [hh]

theorem extract_two (P : Matrix N M ℤ) (A : Matrix M M ℤ) (Q : Matrix M N ℤ)
    (h : (P*A*Q).det ≠ 0) : ∃ ρ κ : N → M, (A.submatrix ρ κ).det ≠ 0 := by
  classical
  obtain ⟨κ,hκ⟩ := extract (P*A) Q h
  change (P * A.submatrix id κ).det ≠ 0 at hκ
  have h' : ((A.submatrix id κ).transpose * P.transpose).det ≠ 0 := by
    rwa [← Matrix.transpose_mul, Matrix.det_transpose]
  obtain ⟨ρ,hρ⟩ := extract (A.submatrix id κ).transpose P.transpose h'
  exact ⟨ρ,κ, by rwa [← Matrix.det_transpose]⟩

#print axioms extract_two

open Cycle15.SmithPower Cycle15.SmithGram Cycle16.SmithCoordinates Cycle16.SmithMinorBridge

theorem mat_comp (X Y : ZMap (Fin n) (Fin n)) : mat X * mat Y = mat (compose X Y) := by
  ext i j
  change _ = X.act (Y.act (Pi.single j 1)) i
  rw [coord X]; rfl

theorem reduced_to_diagonal {C : ZMap (Fin n) (Fin n)} (T : DiagonalCert C) :
    mat T.U * mat C * mat T.Vinv = Matrix.diagonal (fun i => (T.s i : ℤ)) := by
  rw [mat_comp, mat_comp]
  ext i j
  change T.U.act (C.act (T.Vinv.act (Pi.single j 1))) i = _
  rw [T.eqn, T.Vr]
  simp [diagonal, Matrix.diagonal_apply, Pi.single_apply]

/-- The actual supplied integral diagonalization automatically produces a
nonzero minor of the full positive-slot size; no oracle for rank/minor choice. -/
theorem exists_smith_minor {C : ZMap (Fin n) (Fin n)} (T : DiagonalCert C) :
    ∃ ρ κ : Slots T.s → Fin n, ((mat C).submatrix ρ κ).det ≠ 0 := by
  classical
  let P := (mat T.U).submatrix (fun k : Slots T.s => k.val) id
  let Q := (mat T.Vinv).submatrix id (fun k : Slots T.s => k.val)
  apply extract_two P (mat C) Q
  have e : P * mat C * Q = Matrix.diagonal (fun k : Slots T.s => (T.s k.val : ℤ)) := by
    ext i j
    change (mat T.U * mat C * mat T.Vinv) i.val j.val = _
    rw [reduced_to_diagonal T]
    by_cases h : i = j
    · subst j; simp
    · have hv : i.val ≠ j.val := fun hh => h (Subtype.ext hh)
      simp [hv,h]
  rw [e, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast Nat.ne_of_gt i.property)

#print axioms reduced_to_diagonal
#print axioms exists_smith_minor


/-- Fully composed existence conclusion: the minor's nonvanishing and its
selection are now conclusions, not supplied certificates. -/
theorem exists_uniform_target_minor (B : Fin n → Fin n → Int) (d : Int) (p : Nat)
    (S : DiagonalCert (shift (matrixMap B) d)) (T : DiagonalCert (targetMap B d p))
    (N : Nat) (hN : 0 < N) (J : Finset (Slots S.s)) (hJ : ∀ i ∈ J, N ∣ S.s i.val) :
    ∃ ρ κ : Slots T.s → Fin n,
      ((mat (targetMap B d p)).submatrix ρ κ).det ≠ 0 ∧
      (N / N.gcd (d.natAbs^(p+1))) ^ J.card ≤
        ((mat (targetMap B d p)).submatrix ρ κ).det.natAbs := by
  obtain ⟨ρ,κ,hn⟩ := exists_smith_minor T
  exact ⟨ρ,κ,hn, uniform_target_minor B d p S T N hN J hJ ρ κ hn⟩

#print axioms exists_uniform_target_minor

end Cycle16.MinorExistence
