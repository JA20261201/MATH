import Std

/-! Two-exponent QR rank transfer: checked scalar bookkeeping only.
The QR frame/Smith estimates feeding these coefficients are separate written proofs. -/
open Lean.Grind Std
namespace Cycle14.QRChord

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K]
open OrderedRing

/-- m is the distance between the integer QR exponents. -/
def gamma (L m t : K) : K :=
  (1-t)*(L-m*t)-((1-t)*(2*L-m*t))^2/(4*L)

theorem factor (L m t : K) (hL : 0 < L) :
    4*L*gamma L m t = t*(1-t)*((2*L-m*t)^2-m^2*t) := by
  have hp : 0 < (4:K)*L := mul_pos (by grind) hL
  have hc := Field.mul_inv_cancel (a:=(4:K)*L) (by grind)
  unfold gamma
  grind [Field.div_eq_mul_inv]

theorem exactGate (L m t : K) (hL : 0 < L) (ht : 0 < t) (hu : t < 1) :
    0 ≤ gamma L m t ↔ m^2*t ≤ (2*L-m*t)^2 := by
  have hp : 0 < (4:K)*L := mul_pos (by grind) hL
  have ht' : 0 < t*(1-t) := mul_pos ht (OrderedAdd.sub_pos_iff.mpr hu)
  have h1 := Field.IsOrdered.mul_le_mul_iff_of_pos_left (a:=(0:K)) (b:=gamma L m t) hp
  have h2 := Field.IsOrdered.mul_le_mul_iff_of_pos_left (a:=(0:K)) (b:=(2*L-m*t)^2-m^2*t) ht'
  have hi := factor L m t hL
  grind

/-- The sum of the weighted exponent and rank terms left after completing the
Frobenius square in the QR-frame proof. It vanishes for equal ranks. -/
def remainder (L m t r s : K) : K :=
  let a := 2*L-m*t
  let b := a+m
  (1-t)*r*(L-a)+t*s*(L-b)+
  (s*((1-t)*a+t*b)^2+(r-s)*((1-t)*a)^2)/(4*L)

theorem remainder_exact (L m t r s : K) (hL : 0 < L) :
    remainder L m t r s = -((r-s)*gamma L m t) := by
  have hp : 0 < (4:K)*L := mul_pos (by grind) hL
  have hc := Field.mul_inv_cancel (a:=(4:K)*L) (by grind)
  unfold remainder gamma
  grind [Field.div_eq_mul_inv]

theorem remainder_nonpos (L m t r s : K) (hL : 0 < L)
    (ht : 0 < t) (hu : t < 1) (hrs : s ≤ r) (hgate : m^2*t ≤ (2*L-m*t)^2) :
    remainder L m t r s ≤ 0 := by
  have h := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hrs) ((exactGate L m t hL ht hu).mpr hgate)
  have hi := remainder_exact L m t r s hL
  grind


/-- The arithmetical log gain in units of log(d), ignoring displacement of
floor(P) by less than one, can never exceed L/2 under the two-exponent gate. -/
theorem gain_identity (L m v : K) (hm : 0 < m) :
    (2*m*(2*L-v)^2)*(L/2-v*(1-v/m)) =
      m*L*(2*L-3*v)^2 + 2*v^2*((2*L-v)^2-m*v) := by
  have hc := Field.mul_inv_cancel (a:=m) (by grind)
  have h2 := Field.mul_inv_cancel (a:=(2:K)) (by grind)
  grind [Field.div_eq_mul_inv]

theorem gain_bound (L m v : K) (hL : 0 < L) (hm : 0 < m)
    (hk : 0 < 2*L-v) (hg : m*v ≤ (2*L-v)^2) :
    v*(1-v/m) ≤ L/2 := by
  have h1 := mul_nonneg (mul_nonneg (Std.le_of_lt hm) (Std.le_of_lt hL))
      (sq_nonneg (a:=2*L-3*v))
  have h2 := mul_nonneg (mul_nonneg (ofNat_nonneg (R:=K) 2) (sq_nonneg (a:=v)))
      (OrderedAdd.sub_nonneg_iff.mpr hg)
  have hf : 0 < 2*m*(2*L-v)^2 :=
    mul_pos (mul_pos (by grind) hm) (sq_pos (by grind))
  have hcompare := Field.IsOrdered.mul_le_mul_iff_of_pos_left
    (a:=(0:K)) (b:=L/2-v*(1-v/m)) hf
  have hi := gain_identity L m v hm
  grind

theorem continuum_optimizer (L : K) (hL : 0 < L) :
    let v := 2*L/3
    let m := 8*L/3
    (2*L-v)^2=m*v ∧ v*(1-v/m)=L/2 := by
  dsimp
  have h2 := Field.mul_inv_cancel (a:=(2:K)) (by grind)
  have h3 := Field.mul_inv_cancel (a:=(3:K)) (by grind)
  have h8 := Field.mul_inv_cancel (a:=(8:K)) (by grind)
  have hL1 := Field.mul_inv_cancel (a:=L) (by grind)
  have hm : 8*L/3 ≠ 0 := by grind [Field.div_eq_mul_inv]
  have hM := Field.mul_inv_cancel hm
  grind [Field.div_eq_mul_inv]

#print axioms factor
#print axioms exactGate
#print axioms remainder_exact
#print axioms remainder_nonpos
#print axioms gain_identity
#print axioms gain_bound
#print axioms continuum_optimizer
end Cycle14.QRChord
