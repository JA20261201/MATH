import CHSmallThird
import CHWeightedCount
import CHWeightedUpper

/-!
# Two transitive interiors and three more vertices, order two modulo three

When both orders are tight, a weighted count uses the extra unit of
rounding at the global threshold. When exactly one order is tight,
the improved bound on the sum of the three indegrees suffices.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s q : ℕ}

namespace Remainder

private theorem unequal_arithmetic {m n a u w i : ℕ}
    (hm : m = 3*r+a) (ha : 4 ≤ a) (hn : n = 3*s+1) (hq : m+n+4 = 3*q)
    (hu : u = allowance m r s q 3) (hw : w = allowance n s r q 3)
    (hi : 15*i+33 ≤ 21*(m+n))
    (first : m*(q-r)+n*q ≤ n*u+i) (second : n*(q-s)+m*q ≤ m*w+i) : False := by
  have ua : 6*u+12 ≤ 2*m+6*q+4*a := by unfold allowance at hu; omega
  have wa : 6*w+8 ≤ 2*n+6*q := by unfold allowance at hw; omega
  have ea : 6*(q-r) = 2*n+8+2*a := by omega
  have eb : 6*(q-s) = 2*m+10 := by omega
  have big : 4*n < m := by
    linarith only [hi,second, Nat.mul_le_mul_left m wa, congrArg (n * ·) eb]
  have cmp := Nat.mul_le_mul_left a big.le
  linarith only [hi,first,Nat.mul_le_mul_left n ua,congrArg (m * ·) ea,
    cmp,Nat.mul_le_mul_left m ha,big]

private theorem one_tight (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : 3*r+4 ≤ X.card) (sy : Y.card = 3*s+1) (tz : Z.card = 3)
    (hq : X.card+Y.card+4 = 3*q) : False := by
  have tot : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have deg : ∀ v ∈ X ∪ Y ∪ Z, (X ∪ Y ∪ Z).card+1 ≤ 3*(out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := d v hv; omega
  have cap (z : α) (hz : z ∈ Z) :
      15*(out (flip R) (X ∪ Y ∪ Z) z).card+11 ≤ 7*(X.card+Y.card) := by
    have h := indegree_fifteen o f deg (by omega) (mem_union_right (X ∪ Y) hz)
    omega
  have hi := sum_le_sum cap
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),sum_const_nat (fun _ _ => rfl),
    tz,← mul_sum] at hi
  have first := single_count xy rest o f d tx gx (fun y hy => (gy y hy).1.le) Remainder.cap
  rw [union_comm X Y] at rest o f d first hi
  have second := single_count xy.symm rest o f d ty gy (fun x hx => (gx x hx).1.le) Remainder.cap
  rw [tz] at first second
  apply unequal_arithmetic (r := r) (a := X.card-3*r) (by omega) (by omega)
    sy hq rfl rfl _ first second
  omega

private theorem both_tight (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+1) (tz : Z.card = 3)
    (ord : Y.card ≤ X.card) : False := by
  have first := weighted_lower xy rest o f d tx gx gy sx sy tz
  have ub := weighted_upper xy rest o f d tx ty gx gy sx sy tz ord
  rw [union_comm X Y] at rest o f d
  rw [Nat.add_comm r s] at d
  have second := weighted_lower xy.symm rest o f d ty gy gx sy sx tz
  dsimp only at ub
  omega

end Remainder

/-- Three extra vertices are unrestricted whenever the full order is
two modulo three, regardless of the transitive orders and degrees. -/
theorem triangle_three_mod_two
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (sz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (mod : (X ∪ Y ∪ Z).card % 3 = 2) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  obtain ⟨r,gx⟩ := tx.reg
  obtain ⟨s,gy⟩ := ty.reg
  intro f
  have xs : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have ys : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have hr := vt_bound nx (o.sub xs) (f.sub xs) tx gx
  have hs := vt_bound ny (o.sub ys) (f.sub ys) ty gy
  have total : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,sz]
  let q := ((X ∪ Y ∪ Z).card+2)/3
  have hq : X.card+Y.card+4 = 3*q := by unfold q; omega
  have d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  by_cases sx : X.card = 3*r+1
  · by_cases sy : Y.card = 3*s+1
    · rw [show q = r+s+2 by omega] at d
      rcases le_total Y.card X.card with ord|ord
      · exact Remainder.both_tight xy rest o f d tx ty gx gy sx sy sz ord
      rw [union_comm X Y] at rest o f d
      rw [Nat.add_comm r s] at d
      exact Remainder.both_tight xy.symm rest o f d ty tx gy gx sy sx sz ord
    rw [union_comm X Y] at rest o f d
    exact Remainder.one_tight xy.symm rest o f d ty tx gy gx (by omega) sx sz (by omega)
  by_cases sy : Y.card = 3*s+1
  · exact Remainder.one_tight xy rest o f d tx ty gx gy (by omega) sy sz hq
  exact triangle_small_third xy rest nx ny o deg tx ty gx gy (q := q) rfl
    (.inr (.inr ⟨sz,.inr (.inl ⟨hq.le,by omega,by omega⟩)⟩)) f

end CH
#print axioms CH.triangle_three_mod_two
