import CHJointCount

/-!
# At least one of the six cuts has a small boundary

If all contacts were small, the two witness counts would force the
first part to be at least as large as the second. At a vertex of Z
with at most one successor in Z, too many arcs would then have to
pass from the first part into the complement of the witnesses.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

private theorem obstruction {r s m n b d y T K L : ℕ}
    (sx : m = 3*r+1) (sy : n = 3*s+2) (large : 63 ≤ m+n)
    (budget : 16*(T+(m+n)) ≤ 3*(11*m+max (11*n) (16*(2*s+2))))
    (left : 4*(m+n) ≤ 3*(T+K)) (right : 2*m+5*n ≤ 3*(T+L))
    (load : 3*(K+L) ≤ T)
    (sent : r+s+1 ≤ b+d) (got : K ≤ y)
    (cut : 16*(d+y) ≤ max (11*n) (16*(2*s+2)))
    (flow : s*b ≤ (n-y)*(r+1)) : False := by
  have traffic : 3*s*b ≤ (n-y)*(m+2) := by
    rw [show m+2 = 3*(r+1) by omega]
    linarith only [flow]
  by_cases big : 32 ≤ n
  · have ord : n ≤ m := by omega
    have lo : 29*m ≤ 48*b+4*n := by omega
    have hi : 48*(n-y)+13*m ≤ 35*n := by omega
    have quad : 13*m*m ≤ 6*m*n+4*n*n+32*m+62*n := by
      linarith only [traffic,Nat.mul_le_mul_left (3*s) lo,Nat.mul_le_mul_right (m+2) hi,
        congrArg (· * m) sy,congrArg (· * n) sy]
    linarith only [quad,ord,big,Nat.mul_le_mul_left m ord,Nat.mul_le_mul_left n ord,
      Nat.mul_le_mul_left m big]
  have ord : n ≤ m := by omega
  have base : 32 ≤ m := by omega
  have lo : 29*m ≤ 48*b+128 := by omega
  have hi : 48*(n-y)+13*m ≤ 32*n+96 := by omega
  have quad : 13*m*m+64 ≤ 3*m*n+128*m+192*n := by
    linarith only [traffic,Nat.mul_le_mul_left (3*s) lo,Nat.mul_le_mul_right (m+2) hi,
      congrArg (· * m) sy,sy]
  linarith only [quad,ord,Nat.mul_le_mul_left m ord,Nat.mul_le_mul_left m base]

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α} {r s : ℕ}

private theorem sparse_extra {V : Finset α} (zs : Z ⊆ V) (o : Oriented R V)
    (tz : Z.card = 3) : ∃ z ∈ Z, (out R Z z).card ≤ 1 := by
  by_contra! h
  have le := sum_le_sum (extra_pair zs o tz)
  have lt := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) h
  have : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
    double_count Z Z R
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),tz] at le
  rw [sum_const_nat (fun _ _ => rfl),tz] at lt
  omega

theorem forced_contact (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) (large : 63 ≤ X.card+Y.card) :
    ¬ contact R X Z (11*X.card) ∨ ¬ contact R Y Z (max (11*Y.card) (16*(2*s+2))) := by
  by_contra! h
  have ratio := ratio_bound xy rest o deg tx ty gx gy sx sy tz f
  have budget := contact_sum xy rest o deg tx ty gx gy sx sy tz f large (by omega) (by omega) h.1 h.2
  obtain ⟨left,right⟩ := both_counts xy rest o deg tx ty gx gy sx sy tz f
  have a := witness_load (R := R) (X := X) (Y := Y) (r := r) (u := 1) tz
  have c := witness_load (R := R) (X := Y) (Y := X) (r := s) (u := 2) tz
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  obtain ⟨z,hz,ez⟩ := sparse_extra zs o tz
  have got := card_le_card (witness_subset (R := R) (X := X) (Y := Y) (r := r) (u := 1) tz hz)
  have sent : r+s+1 ≤ (out R X z).card+(out R Y z).card := by
    have g := d z (zs hz)
    unfold out at g ez ⊢
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at g
    omega
  have flow : s*(out R X z).card ≤ (Y.card - (out (flip R) Y z).card)*(r+1) := by
    rw [union_comm X Y] at rest o f d
    rw [Nat.add_comm r s] at d
    exact two_traffic xy.symm rest o f d tx gy gx sx (by decide) tz hz
  refine obstruction (L := (witnesses R Y X Z s 2).card) sx sy large budget
    (by omega) (by omega) (by omega) sent got ?_ flow
  by_cases hit : 0 < (out R Y z).card
  · exact h.2 z hz hit (by omega)
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have := pair_cap yv xv zs o f d (by rw [union_comm Y X]) tz gx hz (by omega)
  omega

end CH.Remainder

#print axioms CH.Remainder.forced_contact
