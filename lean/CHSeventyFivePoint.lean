import CHBothQuotients

/-!
# A forced large cut at orders 40, 32 and 3

A reverse witness would force five to divide 32. Without one, the
adjusted average forces a contact of at least 23 in the second part.
The five-sevenths bound then restricts one side to at most eight
vertices. The witnesses in that part determine which side it is.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

open Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α}

theorem wide_extra (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X 13) (gy : Reg R Y 10)
    (sx : X.card = 40) (sy : Y.card = 32) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z))
    (cutX : ∀ z ∈ Z, 0 < (out R X z).card → 0 < (out (flip R) X z).card →
      (out R X z).card+(out (flip R) X z).card ≤ 28) :
    ∃ z ∈ Z, 13 ≤ (out R X z).card ∧ 0 < (out R Y z).card ∧
      15 ≤ (out (flip R) Y z).card ∧
      23 ≤ (out R Y z).card+(out (flip R) Y z).card ∧
      9 ≤ (witnesses R X Y Z 13 1).card := by
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have ex : contact R X Z (16*28) := by
    intro z hz p q
    exact Nat.mul_le_mul_left 16 (cutX z hz p q)
  have ey : contact R Y Z (16*24) := by
    intro z hz p q
    have := quarter_profile o f yv ty gy (zs hz) (by omega) p q
    omega
  have budget := contact_sum xy rest o deg tx ty gx gy sx sy tz f
    (by omega) (by decide) (by decide) ex ey
  obtain ⟨left,right⟩ := both_counts xy rest o deg tx ty gx gy sx sy tz f
  have no_rev : (witnesses R Y X Z 10 2).card = 0 := by
    by_contra! pos
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
    obtain ⟨xx,_,b,c⟩ := mem_filter.mp hx
    have div := divisor_gap (u := 2) (B := out R Y x) (C := out (flip R) Y x)
      (o.sub yv) (f.sub yv) ty gy sy (by decide) (by decide) (filter_subset _ _)
      (filter_subset _ _) (vertex_gap o f yv (xv xx)) (by omega) (by omega)
    omega
  have many : 12 ≤ (witnesses R X Y Z 13 1).card := by omega
  have min_arcs : 80 ≤ fromPart R X Z + fromPart R Y Z := by omega
  have size : (X ∪ Y ∪ Z).card = 75 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,sx,sy,tz]
  have go : ∀ v ∈ X ∪ Y ∪ Z, 25 ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  obtain ⟨z,hz,avg⟩ := adjusted_average X Y zs o tz
  have small := extra_pair zs o tz z hz
  have sent : 25 ≤ (out R X z).card+(out R Y z).card+(out R Z z).card := by
    have h := go z (zs hz)
    unfold out at h
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h
  have big_y : 12 ≤ (out (flip R) Y z).card :=
    many.trans (card_le_card (witness_subset tz hz))
  have low_d : (out R Y z).card ≤ 12 := by
    by_cases p : 0 < (out R Y z).card
    · have := ey z hz p (by omega)
      omega
    omega
  have b : 0 < (out R X z).card := by omega
  have cap := pair_cap yv xv zs o f go (by rw [union_comm Y X]) tz gx hz b
  have upper := cutX z hz b (by omega)
  have high : 23 ≤ (out R Y z).card+(out (flip R) Y z).card := by omega
  have d : 0 < (out R Y z).card := by omega
  have step := five_sevenths (u := 2) (B := out R Y z) (C := out (flip R) Y z)
    (o.sub yv) (f.sub yv) ty gy sy (by decide) (by decide) (by omega) (filter_subset _ _)
    (filter_subset _ _) (vertex_gap o f yv (zs hz)) (card_pos.mp d)
    (card_pos.mp (by omega)) (by omega)
  exact ⟨z,hz,by omega,d,by omega,high,by omega⟩

end CH
#print axioms CH.wide_extra
