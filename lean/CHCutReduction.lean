import CHCutBounds
import CHCutTest
import CHSixtySixPoint

/-!
# From two small quotients to the two-row arithmetic test

The boundary limits of the two partitions control the total number of
arcs entering the three extra vertices. Every extra vertex satisfies
the same row constraints with this common total. Choose a sink and
a vertex attaining the adjusted average to obtain the two rows.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {P Q : Finset (Finset α)} {r s a k c j : ℕ}

set_option maxHeartbeats 1200000 in
theorem cut_test_of_quotients (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) (large : 63 ≤ X.card+Y.card)
    (p : LexPartition R X P r 1 a k) (q : LexPartition R Y Q s 2 c j)
    (pk : k ≤ 4) (qj : j ≤ 4) : CutTest r s a c := by
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have cutX (z : α) (hz : z ∈ Z) (b : 0 < (out R X z).card)
      (x : 0 < (out (flip R) X z).card) :=
    fiber_cap p (o.sub xv) (f.sub xv) sx (by decide) (by decide) pk
      (filter_subset _ _) (filter_subset _ _) (vertex_gap o f xv (zs hz))
      (card_pos.mp b) (card_pos.mp x)
  have cutY (z : α) (hz : z ∈ Z) (b : 0 < (out R Y z).card)
      (y : 0 < (out (flip R) Y z).card) :=
    fiber_cap q (o.sub yv) (f.sub yv) sy (by decide) (by decide) qj
      (filter_subset _ _) (filter_subset _ _) (vertex_gap o f yv (zs hz))
      (card_pos.mp b) (card_pos.mp y)
  have ex : contact R X Z (16*(2*r+1+a)) :=
    fun z hz b x => Nat.mul_le_mul_left 16 (cutX z hz b x).1
  have ey : contact R Y Z (16*(2*s+2+c)) :=
    fun z hz b y => Nat.mul_le_mul_left 16 (cutY z hz b y).1
  have budget := contact_sum xy rest o deg tx ty gx gy sx sy tz f large
    (by omega) (by omega) ex ey
  obtain ⟨left,right⟩ := both_counts xy rest o deg tx ty gx gy sx sy tz f
  let T := fromPart R X Z + fromPart R Y Z
  have row (z : α) (hz : z ∈ Z) :
      CutRow r s a c T (out R Z z).card (out R X z).card (out R Y z).card
        (out (flip R) X z).card (out (flip R) Y z).card := by
    have small := extra_pair zs o tz z hz
    have sent : r+s+2 ≤ (out R X z).card+(out R Y z).card+(out R Z z).card := by
      have h := d z (zs hz)
      unfold out at h
      rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
        filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at h
      exact h
    have wx := card_le_card (witness_subset (R := R) (X := Y) (Y := X) (r := s) (u := 2) tz hz)
    have wy := card_le_card (witness_subset (R := R) (X := X) (Y := Y) (r := r) (u := 1) tz hz)
    dsimp only [CutRow,T]
    rw [← sx,← sy]
    refine ⟨by omega,sent,(cut_profile o f xv tx gx (zs hz)).1,
      (cut_profile o f yv ty gy (zs hz)).1,by omega,by omega,?_,?_,?_,?_,
      cutX z hz,cutY z hz,?_⟩
    · rw [union_comm X Y] at rest o f d
      rw [Nat.add_comm r s] at d
      exact two_traffic xy.symm rest o f d tx gy gx sx (by decide) tz hz
    · exact two_traffic xy rest o f d ty gx gy sy (by decide) tz hz
    · intro hb
      have := pair_cap yv xv zs o f d (by rw [union_comm Y X]) tz gx hz hb
      omega
    · intro hd
      have := pair_cap xv yv zs o f d rfl tz gy hz hd
      omega
    intro single two many pos big deficit
    exact four_escape q xy rest o f d gx sx sy tz hz single two many pos big (by omega)
  refine ⟨T,?_,?_,?_,?_⟩
  · unfold T
    omega
  · intro no
    have zero : (witnesses R Y X Z s 2).card = 0 := by
      by_contra! pos
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero pos)
      obtain ⟨xx,_,b,h⟩ := mem_filter.mp hx
      have div := divisor_gap (u := 2) (B := out R Y x) (C := out (flip R) Y x)
        (o.sub yv) (f.sub yv) ty gy sy (by decide) (by decide) (filter_subset _ _)
        (filter_subset _ _) (vertex_gap o f yv (xv xx)) (by omega) (by omega)
      exact no (sy ▸ div)
    unfold T
    omega
  · obtain ⟨z,hz,sink⟩ := sink_three (o.sub zs) (f.sub zs) tz
    have h := row z hz
    rw [sink] at h
    exact ⟨_,_,_,_,h⟩
  obtain ⟨z,hz,avg⟩ := adjusted_average X Y zs o tz
  exact ⟨_,_,_,_,_,row z hz,avg⟩

#print axioms cut_test_of_quotients
end CH.Remainder
