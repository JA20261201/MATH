import CHSixtySix
import CHFiniteTransfer

/-!
# Two transitive interiors and three extra vertices through order 74

The order test above the first surviving pair excludes every order
from 67 through 74. The order-66 argument uses the two quotient
graphs. Only the smaller orders need the separate density input.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

namespace Remainder

theorem Possible.next {m n : ℕ} (h : Possible m n) (more : 63 < m+n) :
    72 ≤ m+n := by
  by_contra! small
  obtain ⟨left,right⟩ := h.lower more.le
  obtain ⟨⟨modm,modn,_,_,_,_⟩,k,j,kl,_,jl,eq⟩ := h
  have limit : n ≤ 43 := by omega
  have kp := Nat.mul_le_mul_left (3*k+1) (show 5 ≤ 3*j+2 by omega)
  rcases show k = 1 ∨ k = 2 by omega with v|v <;> subst k <;> omega

/-- At the next order the arithmetic filter admits the pair (40, 32). -/
theorem possible_at_75 : Possible 40 32 :=
  ⟨⟨by decide,by decide,by decide,by decide,by decide,1,by decide,by decide,
    .inr (by decide)⟩,1,2,by decide,by decide,by decide,by decide⟩

end Remainder

theorem triangle_three_extra_66_to_74 {α : Type*} [DecidableEq α]
    {R : α → α → Prop} {X Y Z : Finset α}
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y)
    (lo : 66 ≤ (X ∪ Y ∪ Z).card) (hi : (X ∪ Y ∪ Z).card ≤ 74) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  by_cases eq : X.card+Y.card = 63
  · exact triangle_three_extra_66 xy rest nx ny tz o deg tx ty eq
  refine triangle_three_extra_test xy rest nx ny tz o deg tx ty (by omega) ⟨?_,?_⟩
  · intro h
    have := h.next (by omega)
    omega
  intro h
  have := h.next (by omega)
  omega

/-- The input for the order range up to 65 is proved in the separate
Lean 4.36.0 build, in supplements/ch96a/Finite.lean. -/
theorem triangle_three_extra_through_74 (bound : Forcing 16933 50000)
    {α : Type} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α}
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (hi : (X ∪ Y ∪ Z).card ≤ 74) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  by_cases small : (X ∪ Y ∪ Z).card ≤ 65
  · exact finite_transfer bound (nx.mono (subset_union_left.trans subset_union_left))
      o deg (.inl small)
  exact triangle_three_extra_66_to_74 xy rest nx ny tz o deg tx ty (by omega) hi

end CH

#print axioms CH.Remainder.Possible.next
#print axioms CH.Remainder.possible_at_75
#print axioms CH.triangle_three_extra_66_to_74
#print axioms CH.triangle_three_extra_through_74
