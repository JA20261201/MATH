import CHBothQuotients
import CHFiniteTransfer

/-!
# Joining the two order ranges

The density input is explicit. The pinned supplementary check proves
it in the upstream toolchain. The order-at-least-66 results in
CHBothQuotients do not use the density input.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s : ℕ}

private theorem order_range (bound : Forcing 16933 50000)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (f : Free R (X ∪ Y ∪ Z)) : 63 ≤ X.card+Y.card := by
  by_contra! small
  have sz : (X ∪ Y ∪ Z).card ≤ 65 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
    omega
  exact finite_transfer bound (nx.mono (subset_union_left.trans subset_union_left))
    o deg (.inl sz) f

theorem triangle_extra_expansion (bound : Forcing 16933 50000)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (exp : Expands R X r ∨ Expands R Y s) : ¬ Free R (X ∪ Y ∪ Z) :=
  fun f => triangle_three_extra_one_expands xy rest nx ny tz o deg tx ty gx gy
    (order_range bound xy rest nx tz o deg f) exp f

theorem triangle_extra_prime (bound : Forcing 16933 50000)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y)
    (pr : Nat.Prime X.card ∨ Nat.Prime Y.card) : ¬ Free R (X ∪ Y ∪ Z) :=
  fun f => triangle_three_extra_prime xy rest nx ny tz o deg tx ty
    (order_range bound xy rest nx tz o deg f) pr f

/-- Includes the nonexpanding 16-vertex example paired with an arbitrary
nonempty transitive interior and three arbitrary vertices. -/
theorem triangle_extra_small_interior (bound : Forcing 16933 50000)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y)
    (small : X.card < 28 ∨ Y.card < 28) : ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have size := order_range bound xy rest nx tz o deg f
  exact triangle_three_extra_small_interior xy rest nx ny tz o deg tx ty size small f

end CH

#print axioms CH.triangle_extra_expansion
#print axioms CH.triangle_extra_prime
#print axioms CH.triangle_extra_small_interior
