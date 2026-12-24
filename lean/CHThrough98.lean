import CHThrough74
import CHCutOrders
import CHCutReduction
import CHCutArithmetic

/-!
# Two vertex-transitive interiors with three extra vertices through order 98

From 75 through 98 the decomposition leaves seven ordered pairs.
The sink and adjusted-average inequalities exclude all seven. No
assumption is made on the arcs between the two interiors.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH
namespace Remainder

/-- A numerical solution of the reduced inequalities at 99 vertices.
This asserts neither the existence of the graph nor the sufficiency
of the inequalities. -/
theorem cut_test_at_99 : CutTest 21 10 5 2 := by
  unfold CutTest
  refine ⟨120,by decide,by decide,⟨25,8,22,16,?_⟩,1,16,16,32,8,?_,by decide⟩ <;>
    dsimp only [CutRow] <;> omega

private theorem excluded {r s a c k j : ℕ} (h : Possible (3*r+1) (3*s+2))
    (lo : 72 ≤ (3*r+1)+(3*s+2)) (hi : (3*r+1)+(3*s+2) ≤ 95)
    (pa : 0 < a) (pc : 0 < c) (pk : 0 < k) (pj : 0 < j)
    (div : 4 ∣ 3*a+1) (rx : r=k*(3*a+1)+a) (sy : s=j*(3*c+2)+c)
    (test : k ≤ 4 → j ≤ 4 → CutTest r s a c) : False := by
  obtain ⟨rfl,rows⟩ := cut_orders h lo hi pa pc pk pj div rx sy
  have bound := Nat.mul_le_mul_left j (show 5 ≤ 3*c+2 by omega)
  have passed := test (by omega) (by omega)
  rcases rows with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact reject_40_35 passed
  · exact reject_28_50 passed
  · exact reject_40_44 passed
  · exact reject_52_32 passed
  · exact reject_52_35 passed
  · exact reject_40_50 passed
  exact reject_40_32 passed

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α} {r s : ℕ}

private theorem impossible_75_to_98
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (tz : Z.card = 3) (f : Free R (X ∪ Y ∪ Z)) (h : TwoQuotients R X Y r s)
    (lo : 72 ≤ X.card+Y.card) (hi : X.card+Y.card ≤ 95) : False := by
  have num := h.possible
  obtain ⟨_,sx,sy,⟨_,_,_,p,div⟩,_,_,_,q,_⟩ := h
  rw [sx,sy] at num
  exact excluded num (by omega) (by omega) p.inner_pos q.inner_pos p.outer_pos q.outer_pos
    div p.degree q.degree (cut_test_of_quotients xy rest o deg tx ty gx gy sx sy tz f
      (by omega) p q)

end Remainder
open Remainder

theorem triangle_three_extra_66_to_98 {α : Type*} [DecidableEq α]
    {R : α → α → Prop} {X Y Z : Finset α}
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y)
    (lo : 66 ≤ (X ∪ Y ∪ Z).card) (hi : (X ∪ Y ∪ Z).card ≤ 98) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  by_cases earlier : (X ∪ Y ∪ Z).card ≤ 74
  · exact triangle_three_extra_66_to_74 xy rest nx ny tz o deg tx ty lo earlier
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  obtain ⟨r,gx⟩ := tx.reg
  obtain ⟨s,gy⟩ := ty.reg
  intro f
  rcases three_extra_quotients xy rest nx ny tz o deg tx ty gx gy (by omega) f with h|h
  · exact impossible_75_to_98 xy rest o deg tx ty gx gy tz f h (by omega) (by omega)
  rw [union_comm X Y] at rest o deg f
  exact impossible_75_to_98 xy.symm rest o deg ty tx gy gx tz f h (by omega) (by omega)

/-- The input for the order range up to 65 is proved in the separate
Lean 4.36.0 build, in supplements/ch96a/Finite.lean. -/
theorem triangle_three_extra_through_98 (bound : Forcing 16933 50000)
    {α : Type} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α}
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (hi : (X ∪ Y ∪ Z).card ≤ 98) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  by_cases small : (X ∪ Y ∪ Z).card ≤ 65
  · exact finite_transfer bound (nx.mono (subset_union_left.trans subset_union_left))
      o deg (.inl small)
  exact triangle_three_extra_66_to_98 xy rest nx ny tz o deg tx ty (by omega) hi

end CH

#print axioms CH.Remainder.cut_test_at_99
#print axioms CH.triangle_three_extra_66_to_98
#print axioms CH.triangle_three_extra_through_98
