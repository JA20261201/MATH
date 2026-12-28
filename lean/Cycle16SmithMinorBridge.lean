import Cycle16SmithCard
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Cycle16.SmithMinorBridge
open Cycle15.SmithPower Cycle15.SmithGram Cycle16.SmithCoordinates Cycle16.SmithCard
open scoped BigOperators

variable {n : Nat} {C : ZMap (Fin n) (Fin n)}

def zlin (A : ZMap (Fin n) (Fin n)) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) where
  toFun := A.act
  map_add' := A.add
  map_smul' := A.scale

def mat (A : ZMap (Fin n) (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => A.act (Pi.single j 1) i

theorem coord (A : ZMap (Fin n) (Fin n)) (x : Fin n → ℤ) (i : Fin n) :
    A.act x i = ∑ k, mat A i k * x k := by
  classical
  have hx : x = ∑ k, x k • Pi.single k (1:ℤ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  change zlin A x i = _
  conv_lhs => rw [hx, map_sum]
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul]
  change x k * A.act _ i = A.act _ i * x k
  exact Int.mul_comm _ _

theorem slotfactor (T : DiagonalCert C) :
    mat C = (mat T.Uinv).submatrix id (fun k : Slots T.s => k.val) *
      Matrix.diagonal (fun k : Slots T.s => (T.s k.val : ℤ)) *
      (mat T.Vmap).submatrix (fun k : Slots T.s => k.val) id := by
  classical
  ext i j
  have h := congrArg (fun x => T.Uinv.act x i) (T.eqn (Pi.single j 1))
  change T.Uinv.act (T.U.act _) i = T.Uinv.act _ i at h
  rw [T.Ul, coord T.Uinv] at h
  change C.act (Pi.single j 1) i = _
  rw [h, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, diagonal, mat]
  have hz (k : Fin n) (hk : ¬0<T.s k) : T.s k = 0 := by omega
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => 0<T.s k)]
  have hn : (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬0<T.s k),
      T.Uinv.act (Pi.single k 1) i * ((T.s k : ℤ) * T.Vmap.act (Pi.single j 1) k)) = 0 :=
    Finset.sum_eq_zero (by intro k hk; simp [hz k (Finset.mem_filter.mp hk).2])
  rw [hn, add_zero]
  rw [Finset.sum_subtype]
  · apply Finset.sum_congr rfl
    intro k _; simp [Int.mul_assoc]
  · intro k; simp

theorem torsion_minor_exact (T : DiagonalCert C) (ρ κ : Slots T.s → Fin n) :
    ((mat C).submatrix ρ κ).det = (Nat.card (Torsion C) : ℤ) *
      (((mat T.Uinv).submatrix ρ (fun i : Slots T.s => i.val)).det *
       ((mat T.Vmap).submatrix (fun i : Slots T.s => i.val) κ).det) := by
  classical
  rw [torsion_order T, Nat.cast_prod, slotfactor T]
  change Matrix.det ((mat T.Uinv).submatrix ρ (fun i : Slots T.s => i.val) *
    Matrix.diagonal (fun k : Slots T.s => (T.s k.val : ℤ)) *
    (mat T.Vmap).submatrix (fun i : Slots T.s => i.val) κ) = _
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  ac_rfl

#print axioms coord
#print axioms slotfactor
#print axioms torsion_minor_exact

/-- Actual singular or nonsingular target.  The free part of the cokernel is
harmless: selectors have one coordinate per positive target Smith slot. -/
theorem torsion_le_minor (T : DiagonalCert C) (ρ κ : Slots T.s → Fin n)
    (hne : ((mat C).submatrix ρ κ).det ≠ 0) :
    Nat.card (Torsion C) ≤ ((mat C).submatrix ρ κ).det.natAbs := by
  have hd : (Nat.card (Torsion C) : ℤ) ∣ ((mat C).submatrix ρ κ).det :=
    ⟨_, torsion_minor_exact T ρ κ⟩
  simpa using Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hd)

/-- End-to-end target-minor lower bound, using the same supplied source and
target diagonal certificates as the Gram/Smith transfer. Existence or search
for a particular nonzero minor is not an input to the formal torsion-order
calculation; its nonvanishing is needed precisely at this numerical bound. -/
theorem uniform_target_minor (B : Fin n → Fin n → Int) (d : Int) (p : Nat)
    (S : DiagonalCert (shift (matrixMap B) d)) (T : DiagonalCert (targetMap B d p))
    (N : Nat) (hN : 0 < N) (J : Finset (Slots S.s)) (hJ : ∀ i ∈ J, N ∣ S.s i.val)
    (ρ κ : Slots T.s → Fin n)
    (hne : ((mat (targetMap B d p)).submatrix ρ κ).det ≠ 0) :
    (N / N.gcd (d.natAbs^(p+1))) ^ J.card ≤
      ((mat (targetMap B d p)).submatrix ρ κ).det.natAbs :=
  (uniform_torsion_bound B d p S T N hN J hJ).trans (torsion_le_minor T ρ κ hne)

#print axioms torsion_le_minor
#print axioms uniform_target_minor

end Cycle16.SmithMinorBridge
