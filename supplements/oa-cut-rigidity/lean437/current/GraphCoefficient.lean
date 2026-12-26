import CleanRowGraph
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

noncomputable section
namespace OA9Third.GraphCoefficient
variable {k f : Type*} [Fintype k] [DecidableEq k]

def coef (Q : ℤ) (B : Matrix k k ℤ) (T : Matrix k f ℤ) (i : k) (j : f) : ℚ :=
  let N : Matrix k k ℤ := 1 + Q • B
  (((N.adjugate * T) i j : ℤ) : ℚ) / (N.det : ℚ)

/-- Exact coefficient formula over any characteristic-zero field: it is a
rational number even if the ordinary CP factors live in the complex field. -/
theorem as_inverse {K : Type*} [Field K] [CharZero K]
    (Q : ℤ) (B : Matrix k k ℤ) (T : Matrix k f ℤ) :
    (1 + (Q:K) • B.map (Int.castRingHom K))⁻¹ * T.map (Int.castRingHom K) =
      (fun i j => (coef Q B T i j : K)) := by
  classical
  let N : Matrix k k ℤ := 1 + Q • B
  let φ := Int.castRingHom K
  have hm : φ.mapMatrix N = 1 + (Q:K) • B.map φ := by
    ext a t
    change (((1 : Matrix k k ℤ) a t + Q * B a t : ℤ) : K) =
      (1 : Matrix k k K) a t + (Q:K) * (B a t:K)
    by_cases e : a = t <;> simp [Matrix.one_apply,e]
  rw [← hm, Matrix.inv_def, Ring.inverse_eq_inv, ← φ.map_det, ← φ.map_adjugate,
    Matrix.smul_mul]
  change (φ N.det)⁻¹ • (N.adjugate.map φ * T.map φ) = _
  rw [← Matrix.map_mul]
  ext i j
  simp [coef,N,φ,Matrix.smul_apply, div_eq_inv_mul]

/-- Actual graph coefficient is integral at p and agrees to precision Q
with the original integer correction, including composite Q with p|Q. -/
theorem norm_bounds (p : ℕ) [Fact p.Prime] (Q : ℤ) (hQ : (p : ℤ) ∣ Q)
    (B : Matrix k k ℤ) (T : Matrix k f ℤ) (i : k) (j : f) :
    padicNorm p (coef Q B T i j) ≤ 1 ∧
    padicNorm p (coef Q B T i j - (T i j : ℚ)) ≤ padicNorm p (Q : ℚ) := by
  classical
  let N : Matrix k k ℤ := 1 + Q • B
  let a := (N.adjugate * T) i j
  have den : padicNorm p (N.det : ℚ) = 1 := by
    apply (padicNorm.int_eq_one_iff _).mpr
    intro dvd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd N.det p).mpr dvd
    have hq0 : (Int.castRingHom (ZMod p)) Q = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hQ
    have he := (CleanRowGraph.clean_minor_residues (Int.castRingHom (ZMod p)) Q hq0 B).1
    change (N.det : ZMod p) = 1 at he
    exact zero_ne_one (hz.symm.trans he)
  have nd : (N.det : ℚ) ≠ 0 := by intro e; simp [e] at den
  change padicNorm p ((a:ℚ) / (N.det:ℚ)) ≤ 1 ∧ _
  constructor
  · rw [padicNorm.div,den,div_one]; exact padicNorm.of_int a
  let π := Int.castRingHom (ZMod Q.natAbs)
  have hq0 : π Q = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr Int.natAbs_dvd_self
  have he := (CleanRowGraph.clean_minor_residues π Q hq0 B).1
  change π N.det = 1 at he
  have ha := congrFun (congrFun (CleanRowGraph.numerator_residue π Q hq0 B T) i) j
  change π a = π (T i j) at ha
  have dvd : Q ∣ a-N.det*T i j := by
    apply Int.natAbs_dvd.mp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change π (_ - _) = 0
    rw [map_sub,map_mul,he,ha,one_mul,sub_self]
  obtain ⟨z,hz⟩ := dvd
  have diff : coef Q B T i j - (T i j : ℚ) = (Q:ℚ) * z / (N.det:ℚ) := by
    change (a:ℚ) / (N.det:ℚ) - _ = _
    apply (eq_div_iff nd).mpr
    rw [sub_mul,div_mul_cancel₀ _ nd,mul_comm (T i j:ℚ)]
    exact_mod_cast hz
  rw [diff,padicNorm.div,den,div_one,padicNorm.mul]
  simpa using mul_le_mul_of_nonneg_left (padicNorm.of_int (p:=p) z) (padicNorm.nonneg (Q:ℚ))
#print axioms as_inverse
#print axioms norm_bounds
end OA9Third.GraphCoefficient
