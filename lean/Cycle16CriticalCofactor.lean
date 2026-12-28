import Std

/-! Finite, explicit D=3 critical cofactor estimates. No dependence on Mathlib. -/
set_option linter.unusedSectionVars false
namespace Cycle16.CriticalCofactor
open Lean.Grind
variable {K : Type} [CommRing K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K] [DecidableLT K]

def mag (x : K) : K := if x < 0 then -x else x

private theorem mag_nonneg (x : K) : 0 ≤ mag x := by unfold mag; split <;> grind
private theorem le_mag (x : K) : x ≤ mag x := by unfold mag; split <;> grind
private theorem neg_le_mag (x : K) : -x ≤ mag x := by unfold mag; split <;> grind
private theorem mag_le {x b : K} (hp : x ≤ b) (hm : -x ≤ b) : mag x ≤ b := by
  unfold mag; split <;> assumption
private theorem mag_add (x y : K) : mag (x+y) ≤ mag x + mag y := by
  have h₁ := le_mag x; have h₂ := le_mag y
  have h₃ := neg_le_mag x; have h₄ := neg_le_mag y
  apply mag_le <;> grind
private theorem mag_sub (x y : K) : mag (x-y) ≤ mag x + mag y := by
  have h₁ := le_mag x; have h₂ := le_mag y
  have h₃ := neg_le_mag x; have h₄ := neg_le_mag y
  apply mag_le <;> grind
private theorem mag_mul (x y : K) : mag (x*y) = mag x * mag y := by
  have pp : 0 ≤ x → 0 ≤ y → 0 ≤ x*y := fun a b => OrderedRing.mul_nonneg a b
  have nn : x ≤ 0 → y ≤ 0 → 0 ≤ x*y := by
    intro a b
    have h := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind)
    grind
  have pn : 0 ≤ x → y ≤ 0 → x*y ≤ 0 := by
    intro a b
    have h := OrderedRing.mul_nonneg a (show 0 ≤ -y by grind)
    grind
  have np : x ≤ 0 → 0 ≤ y → x*y ≤ 0 := by
    intro a b
    have h := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) b
    grind
  unfold mag; split <;> split <;> split <;> grind

structure Vec (A : Type) where
  x : A
  y : A
  z : A

def dot (a b : Vec K) := a.x*b.x + a.y*b.y + a.z*b.z
def cross (a b : Vec K) : Vec K :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩
def det (a b c : Vec K) := dot (cross a b) c

theorem kernel_cofactor (a b : Vec K) :
    dot a (cross a b) = 0 ∧ dot b (cross a b) = 0 := by
  simp only [dot, cross]; constructor <;> grind

theorem cramer_x (a b c u : Vec K) :
    det a b c * u.x =
    (cross a b).x * dot c u + (cross b c).x * dot a u +
    (cross c a).x * dot b u := by
  simp only [det,cross,dot]; grind

private theorem prod_bound {x y X Y : K} (hx : mag x ≤ X) (hy : mag y ≤ Y) :
    mag (x*y) ≤ X*Y := by
  have hX : 0 ≤ X := by have := mag_nonneg x; grind
  have a := OrderedRing.mul_le_mul_of_nonneg_right hx (mag_nonneg y)
  have b := OrderedRing.mul_le_mul_of_nonneg_left hy hX
  rw [mag_mul]; grind

/-- Only the two coordinates perpendicular to the chosen pivot are needed. -/
def sides (a : Vec K) (H : K) := mag a.y ≤ H ∧ mag a.z ≤ H

theorem cross_bound {a b : Vec K} {H : K} (ha : sides a H) (hb : sides b H) :
    mag (cross a b).x ≤ 2*H*H := by
  have p := prod_bound ha.1 hb.2
  have q := prod_bound ha.2 hb.1
  have r := mag_sub (a.y*b.z) (a.z*b.y)
  simp only [cross]; grind

/-- Quantitative signed cofactor estimate: after choosing two off-diagonal
rows a,b and a third row c, this uses only the three measured contractions. -/
theorem pivot_estimate {a b c u : Vec K} {H e : K}
    (ha : sides a H) (hb : sides b H) (hc : sides c H)
    (hA : mag (dot a u) ≤ e) (hB : mag (dot b u) ≤ e) :
    mag (det a b c) * mag u.x ≤ mag (cross a b).x * mag (dot c u) + 4*H*H*e := by
  have p := prod_bound (cross_bound hb hc) hA
  have q := prod_bound (cross_bound hc ha) hB
  let α := (cross a b).x * dot c u
  let β := (cross b c).x * dot a u
  let γ := (cross c a).x * dot b u
  have h₁ := mag_add α β
  have h₂ := mag_add (α+β) γ
  rw [← mag_mul, cramer_x]
  change mag (α+β+γ) ≤ mag (cross a b).x * mag (dot c u) + 4*H*H*e
  have h₃ : mag α = mag (cross a b).x * mag (dot c u) := mag_mul _ _
  change mag β ≤ _ at p
  change mag γ ≤ _ at q
  grind

private theorem cancel_pos {a b t : K} (ht : 0 < t) (h : a*t ≤ b*t) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have h' := OrderedRing.mul_lt_mul_of_pos_right (show b < a by grind) ht
    grind

/-- The off-diagonal small singular-vector budget in dimension 3, with u
rescaled by t³=Qt. If a unit-vector pivot has magnitude ≥1/3, the
rescaled pivot obeys t³ ≤ 3|u.x|. This homogeneous input needs no division. -/
theorem critical_cofactor_D3 {a b c u : Vec K} {t H E M : K}
    (ht : 0 < t) (hM : 0 ≤ M)
    (ha : sides a (H*t)) (hb : sides b (H*t)) (hc : sides c (H*t))
    (hA : mag (dot a u) ≤ E) (hB : mag (dot b u) ≤ E)
    (hC : mag (dot c u) ≤ M*t) (hu : t*t*t ≤ 3*mag u.x)
    (hdet : 1 ≤ mag (det a b c)) (hlarge : 24*H*H*E ≤ t) :
    t*t ≤ 6*M*mag (cross a b).x ∧
      mag (cross a b).x ≤ 2*H*H*(t*t) ∧
      2*mag (det a b c) ≤ 12*M*H*H+1 := by
  let w := mag (cross a b).x
  let δ := mag (det a b c)
  have hw : 0 ≤ w := mag_nonneg _
  have hδ : 0 ≤ δ := mag_nonneg _
  have h₀ := pivot_estimate ha hb hc hA hB
  change δ * mag u.x ≤ w * mag (dot c u) + _ at h₀
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hC hw
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hu hδ
  have h₃ : (δ*(t*t))*t ≤ (3*M*w + 12*H*H*E*t)*t := by grind
  have h₄ := cancel_pos ht h₃
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right hlarge (Std.le_of_lt ht)
  have htt := OrderedRing.mul_pos ht ht
  change 1 ≤ δ at hdet
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_right hdet (Std.le_of_lt htt)
  have wt : w ≤ 2*H*H*(t*t) := by
    have m := cross_bound ha hb
    change w ≤ _ at m
    grind
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_left wt hM
  have h₈ : (2*δ)*(t*t) ≤ (12*M*H*H+1)*(t*t) := by grind
  exact ⟨by change t*t ≤ 6*M*w; grind, wt, cancel_pos htt h₈⟩

attribute [local instance] Ring.intCast Semiring.natCast

def liftZ (a : Vec Int) : Vec K := ⟨a.x, a.y, a.z⟩

theorem det_castZ (a b c : Vec Int) :
    det (liftZ a) (liftZ b) (liftZ c) = ((det a b c : Int) : K) := by
  simp only [det,dot,cross,liftZ,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_sub]

theorem integer_gap {z : Int} (hz : z ≠ 0) : (1:K) ≤ mag (z:K) := by
  have h : (1:K) ≤ (z:K) ∨ (z:K) ≤ -1 := by
    cases z with
    | ofNat n =>
      cases n with
      | zero => contradiction
      | succ n =>
        left; change 1 ≤ ((↑(n+1) : Int) : K)
        rw [Ring.intCast_natCast, Semiring.natCast_succ]
        have := OrderedRing.natCast_nonneg (R := K) (a := n)
        grind
    | negSucc n =>
      right; change ((-((n:Int)+1) : Int) : K) ≤ -1
      rw [Ring.intCast_negSucc]
      have := OrderedRing.natCast_nonneg (R := K) (a := n)
      grind
  have := le_mag (z:K); have := neg_le_mag (z:K); grind

theorem integer_det_gap {a b c : Vec Int} (hn : det a b c ≠ 0) :
    (1:K) ≤ mag (det (liftZ a) (liftZ b) (liftZ c)) := by
  rw [det_castZ]; exact integer_gap hn

/-- Three off-diagonal rows cannot have nonzero determinant once the height
exceeds the explicit threshold. This does not require choosing independent
rows in advance. u is the common approximate input scaled by t³. -/
theorem offdiagonal_minor_vanish {a b c : Vec Int} {u : Vec K} {t H E : K}
    (ht : 0 < t) (hlarge : 18*H*H*E < t)
    (ha : sides (liftZ a) (H*t)) (hb : sides (liftZ b) (H*t))
    (hc : sides (liftZ c) (H*t))
    (hA : mag (dot (liftZ a) u) ≤ E) (hB : mag (dot (liftZ b) u) ≤ E)
    (hC : mag (dot (liftZ c) u) ≤ E) (hu : t*t*t ≤ 3*mag u.x) :
    det a b c = 0 := by
  by_cases hn : det a b c = 0
  · exact hn
  · have gap := integer_det_gap (K := K) hn
    have h₀ := pivot_estimate ha hb hc hA hB
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right gap (mag_nonneg u.x)
    have h₂ := prod_bound (cross_bound ha hb) hC
    rw [mag_mul] at h₂
    have h₃ : (18*H*H*E)*(t*t) < t*(t*t) :=
      OrderedRing.mul_lt_mul_of_pos_right hlarge (OrderedRing.mul_pos ht ht)
    grind

/-- Projective alignment, without normalization or extraction of a primitive
cofactor. Both left sides vanish for exactly matching projective directions. -/
theorem cofactor_alignment {a b u : Vec K} {B E : K}
    (ha : sides a B) (hb : sides b B)
    (hA : mag (dot a u) ≤ E) (hB : mag (dot b u) ≤ E) :
    mag ((cross a b).x*u.y - (cross a b).y*u.x) ≤ 2*B*E ∧
    mag ((cross a b).x*u.z - (cross a b).z*u.x) ≤ 2*B*E := by
  have e1 : (cross a b).x*u.y - (cross a b).y*u.x =
      b.z*dot a u - a.z*dot b u := by simp only [dot,cross]; grind
  have e2 : (cross a b).x*u.z - (cross a b).z*u.x =
      a.y*dot b u - b.y*dot a u := by simp only [dot,cross]; grind
  rw [e1,e2]
  have p := prod_bound hb.2 hA; have q := prod_bound ha.2 hB
  have v := prod_bound ha.1 hB; have w := prod_bound hb.1 hA
  have h₁ := mag_sub (b.z*dot a u) (a.z*dot b u)
  have h₂ := mag_sub (a.y*dot b u) (b.y*dot a u)
  constructor <;> grind

/-- Full integer-row interface: no absolute determinant-gap assumption; the
nonzero minor itself supplies the gap. The last two bounds certify projective
ratio errors O(t⁻⁴), without assuming nonzero denominators. The first bound
and pivot hypothesis imply both denominators are nonzero when t>0. -/
theorem critical_integer_pivot {a b c : Vec Int} {u : Vec K} {t H E M : K}
    (ht : 0 < t) (hH : 0 ≤ H) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (ha : sides (liftZ a) (H*t)) (hb : sides (liftZ b) (H*t))
    (hc : sides (liftZ c) (H*t))
    (hA : mag (dot (liftZ a) u) ≤ E) (hB : mag (dot (liftZ b) u) ≤ E)
    (hC : mag (dot (liftZ c) u) ≤ M*t) (hu : t*t*t ≤ 3*mag u.x)
    (hdet : det a b c ≠ 0) (hlarge : 24*H*H*E ≤ t) :
    let w := cross (liftZ a) (liftZ b)
    t*t ≤ 6*M*mag w.x ∧ mag w.x ≤ 2*H*H*(t*t) ∧
    2*mag ((det a b c : Int) : K) ≤ 12*M*H*H+1 ∧
    t^4 * mag (w.x*u.y-w.y*u.x) ≤ 36*H*E*M*(mag w.x*mag u.x) ∧
    t^4 * mag (w.x*u.z-w.z*u.x) ≤ 36*H*E*M*(mag w.x*mag u.x) := by
  let w := cross (liftZ (K:=K) a) (liftZ b)
  obtain ⟨low, up, dt⟩ := critical_cofactor_D3 ht hM ha hb hc hA hB hC hu
    (integer_det_gap hdet) hlarge
  rw [det_castZ] at dt
  change t*t ≤ 6*M*mag w.x at low
  have tt := OrderedRing.mul_nonneg (Std.le_of_lt ht) (Std.le_of_lt ht)
  have J := OrderedRing.mul_nonneg hH hE
  have j : 0 ≤ 2*H*E := by grind
  have a₁ := OrderedRing.mul_le_mul_of_nonneg_left hu tt
  have a₂ := OrderedRing.mul_le_mul_of_nonneg_right low
    (show 0 ≤ 3*mag u.x by have := mag_nonneg u.x; grind)
  have point : (t*t)*(t*t*t) ≤ 18*M*mag w.x*mag u.x := by grind
  have Hpoint := OrderedRing.mul_le_mul_of_nonneg_right point j
  have divbound : ∀ z : K, mag z ≤ 2*(H*t)*E →
      t^4 * mag z ≤ 36*H*E*M*(mag w.x*mag u.x) := by
    intro z hz
    have pp := OrderedRing.mul_nonneg tt tt
    have ht4 : 0 ≤ t^4 := by grind
    have s := OrderedRing.mul_le_mul_of_nonneg_left hz ht4
    grind
  obtain ⟨jY,jZ⟩ := cofactor_alignment ha hb hA hB
  exact ⟨low, up, dt, divbound _ jY, divbound _ jZ⟩

end Cycle16.CriticalCofactor

#print axioms Cycle16.CriticalCofactor.kernel_cofactor
#print axioms Cycle16.CriticalCofactor.cramer_x
#print axioms Cycle16.CriticalCofactor.cross_bound
#print axioms Cycle16.CriticalCofactor.pivot_estimate
#print axioms Cycle16.CriticalCofactor.integer_det_gap
#print axioms Cycle16.CriticalCofactor.offdiagonal_minor_vanish
#print axioms Cycle16.CriticalCofactor.cofactor_alignment
#print axioms Cycle16.CriticalCofactor.critical_cofactor_D3
#print axioms Cycle16.CriticalCofactor.critical_integer_pivot

