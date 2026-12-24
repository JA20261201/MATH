import CHBase

/-!
# Four equal blocks along a directed cycle

The second block carries the internal transitivity and regularity
hypotheses used in the local cut estimate.
-/

open Finset
namespace CH.Remainder

structure Cycle {α : Type*} [DecidableEq α] (R : α → α → Prop)
    (X J₀ J₁ J₂ J₃ : Finset α) (a h : ℕ) : Prop where
  cover : J₀ ∪ J₁ ∪ (J₂ ∪ J₃) = X
  d01 : Disjoint J₀ J₁
  d23 : Disjoint J₂ J₃
  ds : Disjoint (J₀ ∪ J₁) (J₂ ∪ J₃)
  sz0 : J₀.card = h
  sz1 : J₁.card = h
  sz2 : J₂.card = h
  sz3 : J₃.card = h
  form : h = 3*a+1
  tr1 : VT R J₁
  reg1 : Reg R J₁ a
  e01 : ∀ u ∈ J₀, ∀ v ∈ J₁, R u v
  e12 : ∀ u ∈ J₁, ∀ v ∈ J₂, R u v
  e23 : ∀ u ∈ J₂, ∀ v ∈ J₃, R u v
  e30 : ∀ u ∈ J₃, ∀ v ∈ J₀, R u v

end CH.Remainder

namespace CH.Remainder

theorem Cycle.card {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X J₀ J₁ J₂ J₃ : Finset α} {a h : ℕ} (w : Cycle R X J₀ J₁ J₂ J₃ a h) :
    X.card = 4*h := by
  rw [← w.cover,card_union_of_disjoint w.ds,card_union_of_disjoint w.d01,
    card_union_of_disjoint w.d23,w.sz0,w.sz1,w.sz2,w.sz3]
  omega

end CH.Remainder

#print axioms CH.Remainder.Cycle.card
