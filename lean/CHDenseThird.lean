import CHDenseArithmetic
import CHSingleCount
import CHArithmetic
import CHClash
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Three extra vertices when the total order is divisible by three

Use divisibility of the boundary to derive a quarter-order bound. Both
large parts may fail to expand by their degrees. The third part has size
three and its arcs may be arbitrary subject to orientation.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {r s q : ℕ}

private theorem quarter_atom (p : Blocks R X r) (o : Oriented R X) (f : Free R X)
    (dense : 4*X.card ≤ 15*r) : X.card ≤ 4*p.κ := by
  by_contra! small
  have inner := p.inner_lt o f
  have deg := p.deg
  have ext := p.hle
  have hk := Nat.le_of_dvd (show 0 < p.κ by omega) p.kdiv
  have hm := Nat.le_of_dvd (show 0 < X.card - 4*p.κ by omega)
    (Nat.dvd_sub p.vdiv (dvd_mul_of_dvd_right p.kdiv 4))
  omega

/-- In a sufficiently dense transitive part, every nontrivial boundary
has at least one quarter of the order. -/
theorem expands_quarter (o : Oriented R X) (f : Free R X) (tx : VT R X)
    (gx : Reg R X r) (dense : 4*X.card ≤ 15*r) : Expands R X ((X.card+3)/4) := by
  intro T sub ne ext
  have size : 2 ≤ X.card := by
    have := card_pos.mpr ne
    have := card_le_card (sub_reach R sub)
    omega
  rcases getBlocks size o tx gx with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · have := quarter_atom p o f dense
    have := p.lower T sub ne ext
    omega
  · have := quarter_atom p o.rev f.rev dense
    have : p.κ ≤ (bd R X T).card := p.lower_rev T sub ne ext
    omega

namespace Remainder

private theorem cross_cap (xs : X ⊆ V) (ys : Y ⊆ V) (zs : Z ⊆ V)
    (o : Oriented R V) (f : Free R V) (d : ∀ v ∈ V, q ≤ (out R V v).card)
    (cov : X ∪ Y ∪ Z = V) (size : X.card + Y.card + 3 = 3*q) (tz : Z.card = 3)
    (gy : Reg R Y s) (sy : 3*s+2 ≤ Y.card) {z : α} (hz : z ∈ Z)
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

/-- If both incoming counts are positive, use the quarter bounds.
When one of them vanishes, the size comparison suffices. -/
private theorem local_sum {m n bx by' cx cy e : ℕ}
    (mx : 10 ≤ m) (ny : 10 ≤ n) (mn : 3*m+16 ≤ 5*n) (nm : 3*n+16 ≤ 5*m)
    (total : m+n+3 ≤ 3*(bx+by'+e)) (small : e ≤ 2)
    (ex : 0 < bx → cx + min bx (m - (m+3)/4) ≤ m - (m+3)/4)
    (ey : 0 < by' → cy + min by' (n - (n+3)/4) ≤ n - (n+3)/4)
    (x : 0 < by' → 3*cx ≤ 2*m+1) (y : 0 < bx → 3*cy ≤ 2*n+1) :
    12*(cx+cy)+12 ≤ 5*(m+n)+12*e := by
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
  omega

private theorem total_bound (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card)
    (size : X.card+Y.card+3 = 3*q) (tz : Z.card = 3)
    (gx : Reg R X r) (gy : Reg R Y s)
    (sx : 3*r+2 ≤ X.card) (sy : 3*s+2 ≤ Y.card)
    (tx : VT R X) (ty : VT R Y)
    (dx : 4*X.card ≤ 15*r) (dy : 4*Y.card ≤ 15*s)
    (mn : 3*X.card+16 ≤ 5*Y.card) (nm : 3*Y.card+16 ≤ 5*X.card) :
    12*(∑ z ∈ Z, (out (flip R) (X ∪ Y ∪ Z) z).card) ≤
      15*(X.card+Y.card)+12*(∑ z ∈ Z, (out (flip R) Z z).card) := by
  have xs : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have ys : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have ex := expands_quarter (o.sub xs) (f.sub xs) tx gx dx
  have ey := expands_quarter (o.sub ys) (f.sub ys) ty gy dy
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
  have bound (z : α) (hz : z ∈ Z) :
      12*(out (flip R) (X ∪ Y ∪ Z) z).card+12 ≤
        5*(X.card+Y.card)+12*(out R Z z).card+12*(out (flip R) Z z).card := by
    have dz := d z (zs hz)
    have lo : q ≤ (out R X z).card+(out R Y z).card+(out R Z z).card := by
      unfold out at dz ⊢
      rwa [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
        filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at dz
    have h := local_sum (m := X.card) (n := Y.card) (bx := (out R X z).card)
      (by' := (out R Y z).card) (e := (out R Z z).card)
      (by omega) (by omega) mn nm (by omega) (by have := pair z hz; omega)
      (incoming_expand xs o f ex (zs hz)) (incoming_expand ys o f ey (zs hz))
      (cross_cap xs ys zs o f d rfl size tz gy sy hz)
      (cross_cap ys xs zs o f d (by rw [union_comm Y X]) (by omega) tz gx sx hz)
    have eq : (out (flip R) (X ∪ Y ∪ Z) z).card =
        (out (flip R) X z).card+(out (flip R) Y z).card+(out (flip R) Z z).card := by
      unfold out
      rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
        filter_union,card_union_of_disjoint (disjoint_filter_filter xy)]
    omega
  have high := sum_le_sum bound
  have min := sum_le_sum pair
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),tz] at min
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl),tz,← mul_sum,← mul_sum,← mul_sum] at high
  have h : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
    double_count Z Z R
  omega

end Remainder

/-- For three extra vertices, the order divisible by three is allowed
when the two transitive parts are sufficiently dense and comparable. -/
theorem triangle_dense_third (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (size : X.card+Y.card+3 = 3*q) (tz : Z.card = 3)
    (gx : Reg R X r) (gy : Reg R Y s)
    (sx : 3*r+2 ≤ X.card) (sy : 3*s+2 ≤ Y.card)
    (tx : VT R X) (ty : VT R Y)
    (dx : 4*X.card ≤ 15*r) (dy : 4*Y.card ≤ 15*s)
    (mn : 3*X.card+16 ≤ 5*Y.card) (nm : 3*Y.card+16 ≤ 5*X.card) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have tot : (X ∪ Y ∪ Z).card = 3*q := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz,size]
  have d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have h := Remainder.total_bound xy rest o f d size tz gx gy sx sy tx ty dx dy mn nm
  have a := count_by_vertex (U := fun _ => Remainder.allowance X.card r s q 3)
    xy rest o f d tx gx (fun y hy => by rw [(gy y hy).1,tz]; exact Remainder.cap)
  rw [sum_const_nat (fun _ _ => rfl)] at a
  rw [union_comm X Y] at rest o f d a h
  have b := count_by_vertex (U := fun _ => Remainder.allowance Y.card s r q 3)
    xy.symm rest o f d ty gy (fun x hx => by rw [(gx x hx).1,tz]; exact Remainder.cap)
  rw [sum_const_nat (fun _ _ => rfl)] at b
  rcases le_total Y.card X.card with ord|ord
  · have := Remainder.dense_compare ord sx sy size
    omega
  rw [Nat.add_comm X.card Y.card] at size h
  have := Remainder.dense_compare ord sy sx size
  omega

end CH
#print axioms CH.expands_quarter
#print axioms CH.triangle_dense_third
