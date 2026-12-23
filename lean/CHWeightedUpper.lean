import CHDenseThird
import CHFifteen

/-!
# Three extra vertices and two blocks of orders 3r+1, 3s+1

For close orders we bound the sum of the two incoming degrees.
When the orders separate, weight the smaller part more heavily.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {r s q : ℕ}

private theorem cross_three (xs : X ⊆ V) (ys : Y ⊆ V) (zs : Z ⊆ V)
    (o : Oriented R V) (f : Free R V) (d : ∀ v ∈ V, q ≤ (out R V v).card)
    (cov : X ∪ Y ∪ Z = V) (size : X.card + Y.card + 4 = 3*q) (tz : Z.card = 3)
    (gy : Reg R Y s) (sy : 3*s+1 ≤ Y.card) {z : α} (hz : z ∈ Z)
    (hit : 0 < (out R Y z).card) : 3*(out (flip R) X z).card ≤ 2*X.card+1 := by
  obtain ⟨y,hy⟩ := card_pos.mp hit
  obtain ⟨hy,zy⟩ := mem_filter.mp hy
  have fewer : (out R Z y).card < Z.card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z,hz,fun e => ?_⟩
    exact o z (zs hz) y (ys hy) zy (mem_filter.mp e).2
  have avoid := avoid_arc xs rfl f (zs hz) (ys hy) zy
  have dy := d y (ys hy)
  have eq : out R V y = out R X y ∪ out R Y y ∪ out R Z y := by
    unfold out
    rw [← cov,filter_union,filter_union]
  rw [eq] at dy
  have := card_union_le (out R X y) (out R Y y)
  have := card_union_le (out R X y ∪ out R Y y) (out R Z y)
  have := (gy y hy).1
  omega

set_option maxHeartbeats 1000000 in
private theorem near_three {m n r s bx by' cx cy e : ℕ}
    (mx : m = 3*r+1) (ny : n = 3*s+1) (ord : n ≤ m)
    (size : 20 ≤ m+n) (sep : m < 4*n) (cas : 5*m ≤ 7*n)
    (cap : 15*(cx+cy)+11 ≤ 7*(m+n))
    (total : m+n+4 ≤ 3*(bx+by'+e)) (small : e ≤ 2)
    (ex : 0 < bx → cx + min bx (m - (m+3)/4) ≤ m - (m+3)/4)
    (ey : 0 < by' → cy + min by' (n - (n+3)/4) ≤ n - (n+3)/4)
    (x : 0 < by' → 3*cx ≤ 2*m+1) (y : 0 < bx → 3*cy ≤ 2*n+1) :
    14*(cx+cy)+11 < 6*(m+n)+11*e := by
  by_cases c : cx = 0
  · by_cases b : bx = 0
    · have := ey (by omega)
      omega
    have := y (by omega)
    omega
  by_cases d : cy = 0
  · by_cases b : by' = 0
    · have := ex (by omega)
      omega
    have := x (by omega)
    have three : 3 ≤ s := by omega
    by_cases h : s = 3
    · have smallr : r ≤ 4 := by omega
      omega
    omega
  have a : 4*(bx+cx) ≤ 3*m := by
    by_cases b : bx = 0
    · have := x (by omega)
      omega
    have := ex (by omega)
    omega
  have h : 4*(by'+cy) ≤ 3*n := by
    by_cases b : by' = 0
    · have := y (by omega)
      omega
    have := ey (by omega)
    omega
  omega

set_option maxHeartbeats 1000000 in
private theorem far_three {m n r s bx by' cx cy e : ℕ}
    (mx : m = 3*r+1) (ny : n = 3*s+1) (ord : n ≤ m)
    (size : 20 ≤ m+n) (sep : m < 4*n) (cas : 7*n < 5*m)
    (cap : 15*(cx+cy)+11 ≤ 7*(m+n))
    (total : m+n+4 ≤ 3*(bx+by'+e)) (small : e ≤ 2)
    (ex : 0 < bx → cx + min bx (m - (m+3)/4) ≤ m - (m+3)/4)
    (ey : 0 < by' → cy + min by' (n - (n+3)/4) ≤ n - (n+3)/4)
    (x : 0 < by' → 3*cx ≤ 2*m+1) (y : 0 < bx → 3*cy ≤ 2*n+1) :
    9*cx+12*cy+9 < 5*m+4*n+9*e := by
  by_cases c : cx = 0
  · by_cases b : bx = 0
    · have := ey (by omega)
      omega
    have := y (by omega)
    omega
  by_cases d : cy = 0
  · by_cases b : by' = 0
    · have := ex (by omega)
      omega
    have := x (by omega)
    omega
  have a : 4*(bx+cx) ≤ 3*m := by
    by_cases b : bx = 0
    · have := x (by omega)
      omega
    have := ex (by omega)
    omega
  have h : 4*(by'+cy) ≤ 3*n := by
    by_cases b : by' = 0
    · have := y (by omega)
      omega
    have := ey (by omega)
    omega
  have : 3*cy ≤ 2*n+1 := by
    by_cases q : bx = 0
    · omega
    exact y (by omega)
  omega

theorem weighted_upper (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+1) (tz : Z.card = 3)
    (ord : Y.card ≤ X.card) :
    let A := ∑ z ∈ Z, (out (flip R) X z).card
    let B := ∑ z ∈ Z, (out (flip R) Y z).card
    7*(A+B) < 9*(X.card+Y.card) ∨ 3*A+4*B < 5*X.card+4*Y.card := by
  dsimp only
  have xs : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have ys : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have tot : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have deg : ∀ v ∈ X ∪ Y ∪ Z, (X ∪ Y ∪ Z).card+1 ≤ 3*(out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := d v hv; omega
  have cap (z : α) (hz : z ∈ Z) :
      15*((out (flip R) X z).card+(out (flip R) Y z).card)+11 ≤ 7*(X.card+Y.card) := by
    have h := indegree_fifteen o f deg (by omega) (zs hz)
    unfold out at h ⊢
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at h
    omega
  have hi := sum_le_sum cap
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),sum_const_nat (fun _ _ => rfl),
    tz,← mul_sum,sum_add_distrib] at hi
  by_cases low : X.card+Y.card < 20
  · left; omega
  by_cases large : 4*Y.card ≤ X.card
  · right
    have h := sum_le_sum (fun z (_ : z ∈ Z) =>
      show (out (flip R) Y z).card ≤ Y.card from card_le_card (filter_subset _ _))
    rw [sum_const_nat (fun _ _ => rfl),tz] at h
    omega
  have ex := expands_quarter (o.sub xs) (f.sub xs) tx gx (by omega)
  have ey := expands_quarter (o.sub ys) (f.sub ys) ty gy (by omega)
  have pair (z : α) (hz : z ∈ Z) :
      (out R Z z).card + (out (flip R) Z z).card ≤ 2 := by
    have di : Disjoint (out R Z z) (out (flip R) Z z) := by
      refine disjoint_left.mpr fun w h h' => ?_
      obtain ⟨hw,edge⟩ := mem_filter.mp h
      exact o z (zs hz) w (zs hw) edge (mem_filter.mp h').2
    have miss : z ∉ out R Z z ∪ out (flip R) Z z := by
      intro h
      have zz : R z z := (mem_union.mp h).elim
        (fun e => (mem_filter.mp e).2) (fun e => (mem_filter.mp e).2)
      exact o z (zs hz) z (zs hz) zz zz
    have h : (insert z (out R Z z ∪ out (flip R) Z z)).card ≤ Z.card :=
      card_le_card (insert_subset hz (union_subset (filter_subset _ _) (filter_subset _ _)))
    rw [card_insert_of_notMem miss,card_union_of_disjoint di,tz] at h
    omega

  have min := sum_le_sum pair
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),tz] at min
  have h : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
    double_count Z Z R
  have lo (z : α) (hz : z ∈ Z) : X.card+Y.card+4 ≤
      3*((out R X z).card+(out R Y z).card+(out R Z z).card) := by
    have dz := d z (zs hz)
    unfold out at dz ⊢
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at dz
    omega
  rcases le_or_gt (5*X.card) (7*Y.card) with cmp|cmp
  · left
    have bound (z : α) (hz : z ∈ Z) :=
      near_three sx sy ord (by omega) (by omega) cmp (cap z hz) (lo z hz) (by have := pair z hz; omega)
        (incoming_expand xs o f ex (zs hz)) (incoming_expand ys o f ey (zs hz))
        (cross_three xs ys zs o f d rfl (by omega) tz gy sy.ge hz)
        (cross_three ys xs zs o f d (by rw [union_comm Y X]) (by omega) tz gx sx.ge hz)
    have ub := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) bound
    simp only [sum_add_distrib, ← mul_sum, sum_const_nat (fun _ _ => rfl),tz] at ub
    omega
  · right
    have bound (z : α) (hz : z ∈ Z) :=
      far_three sx sy ord (by omega) (by omega) cmp (cap z hz) (lo z hz) (by have := pair z hz; omega)
        (incoming_expand xs o f ex (zs hz)) (incoming_expand ys o f ey (zs hz))
        (cross_three xs ys zs o f d rfl (by omega) tz gy sy.ge hz)
        (cross_three ys xs zs o f d (by rw [union_comm Y X]) (by omega) tz gx sx.ge hz)
    have ub := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) bound
    simp only [sum_add_distrib, ← mul_sum, sum_const_nat (fun _ _ => rfl),tz] at ub
    omega
end CH.Remainder
#print axioms CH.Remainder.weighted_upper
