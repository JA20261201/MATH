import OA9ThirdLossKernel
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reverse splice divisibility from a rational rank bound on the signed integer
cut. No integral inverse is assumed; its denominator is cleared by the adjugate. -/
noncomputable section
namespace OA9Third.ReverseCut
open Matrix OA9Third.KernelBridge
abbrev Index := Fin 9
abbrev Edge := Fin 3
abbrev Sq (R : Type*) := Matrix Index Index R

def grid {R : Type*} [CommRing R] (q : R) (B : Sq R) : Sq R := 1 + q • B

private theorem grid_map {S : Type*} [CommRing S] (q : ℤ) (B : Sq ℤ) :
    (Int.castRingHom S).mapMatrix (grid q B) =
      grid (q:S) ((Int.castRingHom S).mapMatrix B) := by
  ext i j
  change (((1 : Sq ℤ) i j + q * B i j:ℤ):S) =
    (1 : Sq S) i j + (q:S) * (B i j:S)
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

private theorem det_ne_zero (q : ℕ) (hq : 2 ≤ q) (B : Sq ℤ) :
    (grid (q:ℤ) B).det ≠ 0 := by
  have : Fact (1 < q) := ⟨hq⟩
  intro hz
  have he := (Int.castRingHom (ZMod q)).map_det (grid (q:ℤ) B)
  rw [hz, map_zero, grid_map] at he
  simp [grid] at he

/-- The actual signed update acting on an arbitrary vector of its three entries. -/
def columnMatrix (K : Type*) [Field K] (I : Edge → Index) (s : Edge → ℤ) : Matrix Index Edge K :=
  Matrix.of (fun (i : Index) (e : Edge) => (Pi.single (I e) (s e : K) : Index → K) i)

def rowMatrix (K : Type*) [Field K] (J : Edge → Index) : Matrix Edge Index K :=
  Matrix.of (fun (e : Edge) (i : Index) => (Pi.single (J e) (1 : K) : Index → K) i)

private theorem adj_entry {K : Type*} [Field K] (N : Sq K) (d : K) (hd : d ≠ 0) (hn : N.det ≠ 0)
    (I J : Edge → Index) (s : Edge → ℤ)
    (hr : Module.finrank K (LinearMap.range ((d • N).mulVecLin +
      ((columnMatrix K I s).mulVecLin).comp (gather J))) ≤ 6) (j : Edge) :
    N.adjugate (J j) (I j) * (s j:K) = -(d * N.det) := by
  classical
  let A := d • N
  have hu : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hd) hn
  let e := A.toLinearEquiv' (A.isUnit_iff_isUnit_det.mpr hu).nonempty_invertible.some
  have hU (k : Edge) : (columnMatrix K I s).mulVecLin (Pi.single k 1) = Pi.single (I k) (s k : K) := by
    funext i
    change (columnMatrix K I s i) ⬝ᵥ Pi.single k 1 = _
    rw [dotProduct_single, mul_one]
    rfl
  have rev := reverse_entry_of_rank_le_six e ((columnMatrix K I s).mulVecLin) I J (fun k => (s k : K)) hU hr j j
  have hrev : e.symm (Pi.single (I j) (s j : K)) (J j) = -1 := by simpa using rev
  let v : Index → K := Pi.single (I j) (s j : K)
  have hh : e (N.adjugate *ᵥ v) = (d * N.det) • v := by
    change (d • N) *ᵥ (N.adjugate *ᵥ v) = _
    rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
  have hh' := congrArg (fun w => e.symm w (J j)) hh
  rw [e.symm_apply_apply, map_smul, Pi.smul_apply] at hh'
  change (N.adjugate *ᵥ v) (J j) = (d * N.det) * e.symm v (J j) at hh'
  rw [show e.symm v (J j) = -1 from hrev, mul_neg, mul_one] at hh'
  exact (dotProduct_single (N.adjugate (J j)) (s j : K) (I j)).symm.trans hh'

/-- For a square-zero scalar, the conjugate grid is the exact inverse. -/
private theorem mod_inverse {R : Type*} [CommRing R] (q : R) (B : Sq R) (hz : q*q = 0) :
    grid q B * (1 - q • B) = 1 := by
  simp [grid, Matrix.add_mul, Matrix.mul_sub, smul_smul, hz]

/-- In the second-order quotient the adjugate row equality forces the actual reverse coefficient. -/
private theorem mod_cancel {R : Type*} [CommRing R] (q d s : R) (B : Sq R) (hz : q*q = 0)
    (i j : Index)
    (h : (grid q B).adjugate i j * s = -(d*(grid q B).det)) :
    d + s * (1 : Sq R) i j - s*q*B i j = 0 := by
  let N := grid q B
  let P : Sq R := 1 - q • B
  have hNP : N * P = 1 := mod_inverse q B hz
  have hu := Matrix.isUnit_det_of_right_inverse hNP
  have ha : N.adjugate = N.det • P := by
    calc
      N.adjugate = N.adjugate * (N * P) := by rw [hNP, Matrix.mul_one]
      _ = N.det • P := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  change N.adjugate i j * s = -(d*N.det) at h
  rw [ha] at h
  have hp : P i j = (1 : Sq R) i j - q * B i j := rfl
  change (N.det * P i j) * s = -(d*N.det) at h
  rw [hp] at h
  apply hu.mul_right_injective
  linear_combination h

theorem reverse_cut_full (K : Type*) [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (d : ℤ) (hd : d ≠ 0)
    (B : Sq ℤ) (I J : Edge → Index) (s : Edge → ℤ)
    (hr : (((d:K) • ((Int.castRingHom K).mapMatrix (grid (q:ℤ) B))) +
      columnMatrix K I s * rowMatrix K J).rank ≤ 6)
    (k : Edge) :
    (q:ℤ)^2 ∣ d + s k * (1 : Sq ℤ) (J k) (I k) - s k * q * B (J k) (I k) := by
  classical
  let N := grid (q:ℤ) B
  let f := Int.castRingHom K
  have hn : (f.mapMatrix N).det ≠ 0 := by
    rw [← f.map_det]
    change (N.det:K) ≠ 0
    exact_mod_cast det_ne_zero q hq B
  have hg : (rowMatrix K J).mulVecLin = gather J := by
    apply LinearMap.ext
    intro x
    funext e
    change (Pi.single (J e) (1:K)) ⬝ᵥ x = x (J e)
    simp
  rw [← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add, Matrix.mulVecLin_mul, hg] at hr
  have he := adj_entry (f.mapMatrix N) (d:K) (by exact_mod_cast hd) hn I J s hr k
  rw [← f.map_det, ← f.map_adjugate] at he
  change (N.adjugate (J k) (I k):K) * (s k:K) = -((d:K)*(N.det:K)) at he
  have hi : N.adjugate (J k) (I k) * s k = -(d*N.det) := by exact_mod_cast he
  let R := ZMod (q^2)
  let g := Int.castRingHom R
  have hmod := congrArg g hi
  simp only [map_mul, map_neg] at hmod
  have ha : g (N.adjugate (J k) (I k)) = (g.mapMatrix N).adjugate (J k) (I k) :=
    congrArg (fun A : Sq R => A (J k) (I k)) (g.map_adjugate N)
  rw [ha, g.map_det] at hmod
  have hgrid : g.mapMatrix N = grid (q:R) (g.mapMatrix B) := by
    simpa [N,g] using grid_map (S:=R) (q:ℤ) B
  rw [hgrid] at hmod
  have hsq : (q:R)*(q:R) = 0 := by
    rw [← Nat.cast_mul, ← pow_two]
    exact ZMod.natCast_self _
  have hzero := mod_cancel (q:R) (g d) (g (s k)) (g.mapMatrix B) hsq (J k) (I k) hmod
  have hcast : ((d + s k * (1 : Sq ℤ) (J k) (I k) - s k * q * B (J k) (I k):ℤ):R) = 0 := by
    by_cases h : J k = I k <;> simpa [g, Matrix.one_apply, h] using hzero
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q^2)).mp hcast

/-- For a nonloop reverse splice, no sign hypothesis and no localization are required. -/
theorem reverse_cut_divisibility (K : Type*) [Field K] [CharZero K] (q : ℕ) (hq : 2 ≤ q) (d : ℤ) (hd : d ≠ 0)
    (B : Sq ℤ) (I J : Edge → Index) (s : Edge → ℤ)
    (hr : (((d:K) • ((Int.castRingHom K).mapMatrix (grid (q:ℤ) B))) +
      columnMatrix K I s * rowMatrix K J).rank ≤ 6)
    (k : Edge) (hne : J k ≠ I k) :
    (q:ℤ)^2 ∣ d - s k * q * B (J k) (I k) := by
  simpa [Matrix.one_apply, hne] using reverse_cut_full K q hq d hd B I J s hr k

#print axioms reverse_cut_full
#print axioms reverse_cut_divisibility
end OA9Third.ReverseCut
