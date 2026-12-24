import CHExpandingArithmetic
import CHJointCount
import CHFourCover
import CHReverseWindow

/-!
# A large cut in the part of defect two

At a vertex realizing at least the adjusted average, a small cut
on the second side forces an almost complete pair of consecutive
fibers in a four-cycle on the first side. The reverse count in those
fibers contradicts the number of witnesses required in the second part.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {r s : ℕ}

theorem adjusted_average (X Y : Finset α) (zs : Z ⊆ V) (o : Oriented R V)
    (tz : Z.card = 3) :
    ∃ z ∈ Z, fromPart R X Z + fromPart R Y Z + 3*(out R Z z).card ≤
      3*((out (flip R) X z).card+(out (flip R) Y z).card+1) := by
  by_contra! bad
  have le := sum_le_sum (extra_pair zs o tz)
  have lt := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) bad
  have : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
    double_count Z Z R
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),tz] at le
  simp only [sum_add_distrib, ← mul_sum, sum_const_nat (fun _ _ => rfl),tz] at lt
  unfold fromPart at lt
  omega

/-- Rounding both sets up to full fibers controls the side above half. -/
private theorem half_step {B C : Finset α} (o : Oriented R X) (f : Free R X)
    (tx : VT R X) (gx : Reg R X r) (size : X.card = 3*r+1) (large : 16 ≤ X.card)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nc : C.Nonempty)
    (wide : X.card < 2*B.card) (high : 7*X.card < 10*(B.card+C.card)) :
    7*C.card ≤ X.card := by
  obtain ⟨_,a,k,l,kl,ku,_,i,_,iu,ib,ic⟩ := quotient_steps o f tx gx size (by decide)
    (by decide) (.inl (by omega)) bs cs gap (card_pos.mp (by omega)) nc (by omega)
  have tot : X.card = (3*k+1)*(3*a+1) := by rw [size,l.degree]; ring
  have bound := Nat.mul_le_mul_right (3*a+1) (show i ≤ 2*k+1 by omega)
  rw [Nat.sub_mul] at ic
  rcases show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega with eq|eq|eq|eq
  · subst k
    have := Nat.mul_le_mul_right (3*a+1) iu
    omega
  · subst k
    have lower : 4 ≤ i := by
      by_contra! low
      have := Nat.mul_le_mul_right (3*a+1) (show i ≤ 3 by omega)
      omega
    have := Nat.mul_le_mul_right (3*a+1) lower
    omega
  · subst k
    omega
  subst k
  omega

theorem second_contact (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) (large : 350 ≤ Y.card) :
    ∃ z ∈ Z, 0 < (out R Y z).card ∧ 0 < (out (flip R) Y z).card ∧
      47*Y.card < 70*((out R Y z).card+(out (flip R) Y z).card) := by
  by_contra! bad
  have ratio := double_ratio_bound xy rest o deg tx ty gx gy sx sy tz f
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have go : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have ex : contact R X Z (12*X.card) := by
    intro z hz b c
    have := quarter_profile o f xv tx gx (zs hz) (by omega) b c
    omega
  have ey : contact R Y Z (16*47*Y.card/70) := by
    intro z hz b c
    have := bad z hz b c
    omega
  have budget := contact_sum xy rest o deg tx ty gx gy sx sy tz f
    (by omega) (by omega) (by omega) ex ey
  have bound : 64*(fromPart R X Z + fromPart R Y Z) ≤ 80*X.card+65*Y.card := by omega
  obtain ⟨left,right⟩ := both_counts xy rest o deg tx ty gx gy sx sy tz f
  obtain ⟨z,hz,avg⟩ := adjusted_average X Y zs o tz
  have hit := card_le_card (witness_subset (R := R) (X := X) (Y := Y) (r := r) (u := 1) tz hz)
  have hit' := card_le_card (witness_subset (R := R) (X := Y) (Y := X) (r := s) (u := 2) tz hz)
  have small := extra_pair zs o tz z hz
  have total : r+s+2 ≤ (out R X z).card+(out R Y z).card+(out R Z z).card := by
    have g := go z (zs hz)
    unfold out at g ⊢
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at g
    exact g
  have flow : s*(out R X z).card ≤ (Y.card - (out (flip R) Y z).card)*(r+1) := by
    rw [union_comm X Y] at rest o f go
    rw [Nat.add_comm r s] at go
    exact two_traffic xy.symm rest o f go tx gy gx sx (by decide) tz hz
  have cut : 70*((out R Y z).card+(out (flip R) Y z).card) ≤ 47*Y.card := by
    by_cases q : 0 < (out R Y z).card
    · exact bad z hz q (by omega)
    have := pair_cap yv xv zs o f go (by rw [union_comm Y X]) tz gx hz (by omega)
    omega
  obtain ⟨big,wide,pos⟩ := expanding_arithmetic sx sy large (by omega)
    bound left (by omega) avg cut total (by omega) flow hit
    (fun pos wide high => half_step (B := out R X z) (C := out (flip R) X z)
      (o.sub xv) (f.sub xv) tx gx sx (by omega) (filter_subset _ _) (filter_subset _ _)
      (vertex_gap o f xv (zs hz)) (card_pos.mp pos) wide high)
  obtain ⟨J₀,J₁,J₂,J₃,a,h,w,mh,rx,_,_,miss⟩ := four_cover
    (B := out R X z) (C := out (flip R) X z) (o.sub xv) (f.sub xv) tx gx sx
    (by omega) (filter_subset _ _) (filter_subset _ _) (vertex_gap o f xv (zs hz))
    (card_pos.mp pos) big wide
  have cost := w.witness_cap rx xy rest o f go ty gx gy sy tz hz miss
  omega

end CH.Remainder

#print axioms CH.Remainder.adjusted_average
#print axioms CH.Remainder.second_contact
