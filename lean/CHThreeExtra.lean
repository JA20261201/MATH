import CHDeficitTwo
import CHDeficitFive
import CHHighDeficit
import CHResidueTwo
import CHSharpThird

/-!
# Reduction for two transitive parts and three arbitrary vertices

The residual case forces an exceptional vertex, not just two
congruences on the orders. If the second part has at least twice the
order of the first, there must be a witness in each direction.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s : ℕ}

namespace Remainder

def Residual (R : α → α → Prop) (X Y Z : Finset α) (r s : ℕ) : Prop :=
  X.card = 3*r+1 ∧ Y.card = 3*s+2 ∧ Exceptional R X Y Z r 1 ∧
    (2*X.card ≤ Y.card → Exceptional R Y X Z s 2)

private theorem tight_first (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (sz : Z.card = 3) (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : 3*s < Y.card)
    (mod : (X.card+Y.card+3) % 3 = 0) (f : Free R (X ∪ Y ∪ Z)) :
    Residual R X Y Z r s := by
  by_cases l : 3*s+8 ≤ Y.card
  · exact (triangle_high_deficit xy rest o deg tx gx (fun y hy => (gy y hy).1.le) sx l sz f).elim
  by_cases m : Y.card = 3*s+5
  · exact (triangle_deficit_five xy rest o deg tx ty gx gy sx m sz f).elim
  have n : Y.card = 3*s+2 := by omega
  have tot : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,sz]
  have d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have lo := low_two xy rest o f d tx ty gx gy sx n sz
  refine ⟨sx,n,exceptional_of_low xy rest o f d tx gx gy sx (by omega) sz (.inl rfl) lo,?_⟩
  intro ord
  rw [union_comm X Y] at rest o f d
  rw [Nat.add_comm r s] at d
  exact exceptional_of_low xy.symm rest o f d ty gy gx n (by omega) sz (.inr ⟨rfl,ord⟩)
    (by omega)

end Remainder

theorem three_extra_reduction
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (sz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (f : Free R (X ∪ Y ∪ Z)) :
    Remainder.Residual R X Y Z r s ∨ Remainder.Residual R Y X Z s r := by
  have tot : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,sz]
  by_cases two : (X ∪ Y ∪ Z).card % 3 = 2
  · exact (triangle_three_mod_two xy rest nx ny sz o deg tx ty two f).elim
  let q := ((X ∪ Y ∪ Z).card+2)/3
  by_cases one : (X ∪ Y ∪ Z).card % 3 = 1
  · exact (triangle_small_third xy rest nx ny o deg tx ty gx gy (q := q) rfl
      (.inr (.inr ⟨sz,.inl (by unfold q; omega)⟩)) f).elim
  have hr := vt_bound nx (o.sub (subset_union_left.trans subset_union_left))
    (f.sub (subset_union_left.trans subset_union_left)) tx gx
  have hs := vt_bound ny (o.sub (subset_union_right.trans subset_union_left))
    (f.sub (subset_union_right.trans subset_union_left)) ty gy
  by_cases x : X.card = 3*r+1
  · exact .inl (Remainder.tight_first xy rest sz o deg tx ty gx gy x hs (by omega) f)
  by_cases y : Y.card = 3*s+1
  · rw [union_comm X Y] at rest o deg f
    exact .inr (Remainder.tight_first xy.symm rest sz o deg ty tx gy gx y hr (by omega) f)
  exact (triangle_sharp_third (q := q) xy rest o deg (by unfold q; omega) sz gx gy
    (by omega) (by omega) tx ty f).elim

/-- An order-only corollary. The tight block would have to be 4 modulo 12. -/
theorem triangle_three_extra_orders
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (sz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y)
    (orders : (X.card % 12 ≠ 4 ∨ Y.card % 3 ≠ 2) ∧
      (Y.card % 12 ≠ 4 ∨ X.card % 3 ≠ 2)) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  obtain ⟨r,gx⟩ := tx.reg
  obtain ⟨s,gy⟩ := ty.reg
  intro f
  rcases three_extra_reduction xy rest nx ny sz o deg tx ty gx gy f with h|h
  · obtain ⟨a,b,⟨_,_,_,_,_,div⟩,_⟩ := h
    omega
  obtain ⟨a,b,⟨_,_,_,_,_,div⟩,_⟩ := h
  omega

end CH
#print axioms CH.three_extra_reduction
#print axioms CH.triangle_three_extra_orders
