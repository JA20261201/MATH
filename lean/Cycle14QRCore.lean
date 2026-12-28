import Std

/-! Scalar stability for adjacent QR exponents. With k_j = 2L-t,
`gap4` is four times L times the coefficient of the rank gap.
The ring lemmas use no division; the field layer recovers the coefficient
itself. These theorems prove a scalar inequality only, not the exterior,
QR, Smith, or lattice steps of any matrix argument. -/
open Lean.Grind Std
namespace Cycle14.QRCore
variable {R : Type} [CommRing R]
def gap4 (L t : R) : R := 4*L*((1-t)*(L-t))-((1-t)*(2*L-t))^2
theorem factor (L t : R) :
    gap4 L t = t*(1-t)*((2*L-t)^2-t) := by
  unfold gap4
  grind
theorem base (L t : R) :
    gap4 L t = 4*L*t*(1-t)*(L-1)+L*t*(1-t)^2*(4-t)+(t*(1-t))^2*(L-1) := by
  unfold gap4
  grind
theorem diag (L : R) : gap4 L L = -(L*(1-L))^2 := by
  unfold gap4
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open OrderedRing
theorem baseline (L t : R) (hL : 1 ≤ L) :
    4*L*t*(1-t)*(L-1)+L*t*(1-t)^2*(4-t) ≤ gap4 L t := by
  have hn : 0 ≤ (t*(1-t))^2*(L-1) := mul_nonneg sq_nonneg (OrderedAdd.sub_nonneg_iff.mpr hL)
  have hi := base L t
  grind
theorem nonneg (L t : R) (hL : 1 ≤ L) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ gap4 L t := by
  have h4 : (0:R) ≤ 4 := ofNat_nonneg 4
  have h1 : (0:R) ≤ 1 := zero_le_one
  have hl : 0 ≤ L := by grind
  have hv : 0 ≤ 1-t := OrderedAdd.sub_nonneg_iff.mpr hu
  have hw : 0 ≤ L-1 := OrderedAdd.sub_nonneg_iff.mpr hL
  have hx : 0 ≤ 4-t := by grind
  have ha := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4 hl) ht) hv) hw
  have hb := mul_nonneg (mul_nonneg (mul_nonneg hl ht) (sq_nonneg (a:=1-t))) hx
  have hi := baseline L t hL
  grind
theorem strict (L t : R) (hL : 1 ≤ L) (ht : 0 < t) (hu : t < 1) :
    0 < gap4 L t := by
  have h1 : (0:R) < 1 := zero_lt_one
  have h4 : (0:R) ≤ 4 := ofNat_nonneg 4
  have hl : 0 < L := by grind
  have hv : 0 < 1-t := OrderedAdd.sub_pos_iff.mpr hu
  have hw : 0 ≤ L-1 := OrderedAdd.sub_nonneg_iff.mpr hL
  have hx : 0 < 4-t := by grind
  have ha := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4 (Std.le_of_lt hl)) (Std.le_of_lt ht)) (Std.le_of_lt hv)) hw
  have hb := mul_pos (mul_pos (mul_pos hl ht) (sq_pos (a:=1-t) (by grind))) hx
  have hi := baseline L t hL
  grind
theorem uniform_iff (L : R) (hL : 0 < L) :
    (∀ t : R, 0 ≤ t → t ≤ 1 → 0 ≤ gap4 L t) ↔ 1 ≤ L := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have hl : L < 1 := by grind
    have hh := h L (Std.le_of_lt hL) (Std.le_of_lt hl)
    have hprod : 0 < L*(1-L) := mul_pos hL (OrderedAdd.sub_pos_iff.mpr hl)
    have hs : 0 < (L*(1-L))^2 := sq_pos (by grind)
    have hi := diag L
    grind
  · intro hl t ht hu
    exact nonneg L t hl ht hu

section FieldLayer
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def gamma (L t : K) : K := (1-t)*(L-t)-((1-t)*(2*L-t))^2/(4*L)
theorem gamma_clear (L t : K) (hL : 0 < L) :
    4*L*gamma L t = gap4 L t := by
  have hp : 0 < (4:K)*L := mul_pos (by grind) hL
  have hn : (4:K)*L ≠ 0 := by grind
  have hc := Field.mul_inv_cancel hn
  unfold gamma gap4
  grind [Field.div_eq_mul_inv]

theorem gamma_uniform_iff (L : K) (hL : 0 < L) :
    (∀ t : K, 0 ≤ t → t ≤ 1 → 0 ≤ gamma L t) ↔ 1 ≤ L := by
  have hp : 0 < (4:K)*L := mul_pos (by grind) hL
  constructor
  · intro hall
    apply (uniform_iff L hL).mp
    intro t ht hu
    rw [← gamma_clear L t hL]
    exact mul_nonneg (Std.le_of_lt hp) (hall t ht hu)
  · intro hl t ht hu
    have hg := nonneg L t hl ht hu
    rw [← gamma_clear L t hL] at hg
    have hc := (Field.IsOrdered.mul_le_mul_iff_of_pos_left (a:=(0:K)) (b:=gamma L t) hp)
    grind

theorem gamma_strict (L t : K) (hL : 1 ≤ L) (ht : 0 < t) (hu : t < 1) :
    0 < gamma L t := by
  have hL' : 0 < L := by grind
  have hp : 0 < (4:K)*L := mul_pos (by grind) hL'
  have hg := strict L t hL ht hu
  rw [← gamma_clear L t hL'] at hg
  have hc := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (a:=(0:K)) (b:=gamma L t) hp)
  grind

theorem gamma_baseline (L t : K) (hL : 1 ≤ L) :
    t*(1-t)*(L-1) + (t*(1-t)^2*(4-t))/4 ≤ gamma L t := by
  have hL' : 0 < L := by grind
  have h4 : 0 < (4:K) := by grind
  have hp : 0 < (4:K)*L := mul_pos h4 hL'
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp
  rw [gamma_clear L t hL']
  have hi := baseline L t hL
  have hc := Field.mul_inv_cancel (a:=(4:K)) (by grind)
  grind [Field.div_eq_mul_inv]

theorem gamma_at_self (L : K) (hL : 0 < L) :
    gamma L L = -(L*(1-L)^2)/4 := by
  have h4 : (4:K) ≠ 0 := by grind
  have hL' : L ≠ 0 := by grind
  have h4L : (4:K)*L ≠ 0 := by grind
  have hc := Field.mul_inv_cancel h4
  have j := gamma_clear L L hL
  have h := diag L
  grind [Field.div_eq_mul_inv]

end FieldLayer
#print axioms factor
#print axioms base
#print axioms diag
#print axioms baseline
#print axioms nonneg
#print axioms strict
#print axioms uniform_iff
#print axioms gamma_clear
#print axioms gamma_uniform_iff
#print axioms gamma_strict
#print axioms gamma_baseline
#print axioms gamma_at_self
end Cycle14.QRCore
