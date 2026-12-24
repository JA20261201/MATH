import CHRatioArithmetic
import CHFiveSevenths
import CHTwoTraffic
import CHFifteen
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Relative sizes of the two interiors in the remaining defect pair

For the larger part X and the smaller part Y, count arcs from X into
the three extra vertices with weight three and those from Y with
weight four. The weighted cut bound below gives two different lower
bounds according to the residue of the larger order modulo three.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s : ℕ}

namespace Remainder

private theorem ratio_cap {b c e u : ℕ} (hu : u = 1 ∨ u = 2)
    (he : e ≤ 3) (d : r+2 ≤ b+e)
    (sep : 3*(b+c)+6*r+1 < 4*(3*r+u) ∨ 2*b+c ≤ 3*r+u ∨ b+2*c ≤ 3*r+u) :
    3*c+6 ≤ 3*r+3*u+4*e := by
  rcases hu with h|h <;> omega

private theorem ratio_lower {u v D : ℕ} (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+u) (sy : Y.card = 3*s+v) (tz : Z.card = 3)
    (t : u+v = 3)
    (pol : (u = 1 ∧ D = 4*X.card+4*Y.card) ∨ (u = 2 ∧ D = 5*X.card+2*Y.card)) :
    D ≤ 3*(∑ z ∈ Z, (out (flip R) X z).card) +
      4*(∑ z ∈ Z, (out (flip R) Y z).card) := by
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) :
      r+s+2 ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
    have h := d v hv
    unfold out at h
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h
  have lo (x : α) (hx : x ∈ X) : s+2 ≤ (out R Y x).card + (out R Z x).card := by
    have a := split x (xv hx)
    rw [(gx x hx).1] at a
    omega
  have hi (y : α) (hy : y ∈ Y) :
      3*(out (flip R) X y).card+6 ≤ 3*r+3*u+4*(out R Z y).card := by
    have a := split y (yv hy)
    rw [(gy y hy).1] at a
    have e : (out R Z y).card ≤ Z.card := card_le_card (filter_subset _ _)
    apply ratio_cap (b := (out R X y).card) (by omega) (by omega) (by omega)
    rw [← sx]
    exact (cut_profile o f xv tx gx (yv hy)).2
  have cross (A B : Finset α) :
      (∑ x ∈ A, (out R B x).card) = ∑ y ∈ B, (out (flip R) A y).card :=
    double_count A B R
  have l := sum_le_sum lo
  have h := sum_le_sum hi
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib, cross X Y, cross X Z] at l
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl), ← mul_sum, ← mul_sum, cross Y Z] at h
  rw [sx] at l
  rw [sy] at h
  rcases pol with ⟨hu,hd⟩|⟨hu,hd⟩
  · have hv : v = 2 := by omega
    rw [hd,sx,sy]
    subst u v
    linarith only [l,h]
  have hv : v = 1 := by omega
  rw [hd,sx,sy]
  subst u v
  linarith only [l,h]

/-- At order eight the strict half-degree bound already implies
the quarter bound, although the general density test misses it. -/
private theorem quarter_eight {V : Finset α} (o : Oriented R V) (f : Free R V)
    (yv : Y ⊆ V) (ty : VT R Y) (gy : Reg R Y s)
    (sy : Y.card = 8) (hs : s = 2) {z : α} (hz : z ∈ V)
    (d : 0 < (out R Y z).card) (y : 0 < (out (flip R) Y z).card) :
    4*((out R Y z).card+(out (flip R) Y z).card) ≤ 3*Y.card := by
  have ex : Expands R Y 2 := by
    intro T sub ne ext
    have := inner_expand_sharp (o.sub yv) (f.sub yv) ty gy (by omega) (by omega) sub ne ext
    omega
  have := incoming_expand yv o f ex hz d
  omega

set_option maxHeartbeats 800000 in
private theorem ratio_impossible {u v D : ℕ} (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+u) (sy : Y.card = 3*s+v) (tz : Z.card = 3)
    (t : u+v = 3)
    (pol : (u = 1 ∧ r ≥ 2*s+5 ∧ D = 4*X.card+4*Y.card) ∨
           (u = 2 ∧ r ≥ 2*s+2 ∧ D = 5*X.card+2*Y.card)) : False := by
  have lower : D ≤ 3*(∑ z ∈ Z, (out (flip R) X z).card) +
      4*(∑ z ∈ Z, (out (flip R) Y z).card) :=
    ratio_lower xy rest o f d tx gx gy sx sy tz t (by omega)
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) :
      r+s+2 ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
    have h := d v hv
    unfold out at h
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h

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

  have point (z : α) (hz : z ∈ Z) :
      18*(out (flip R) X z).card+24*(out (flip R) Y z).card+9*(out (flip R) Z z).card <
        2*D+9*(out R Z z).card := by
    have bx := cut_profile o f xv tx gx (zs hz)
    have by' := cut_profile o f yv ty gy (zs hz)
    have mix := two_traffic xy rest o f d ty gx gy sy (by omega) tz hz
    have rev : s*(out R X z).card ≤ (Y.card - (out (flip R) Y z).card)*(r+u) := by
      rw [union_comm X Y] at rest o f d
      rw [Nat.add_comm r s] at d
      exact two_traffic xy.symm rest o f d tx gy gx sx (by omega) tz hz
    have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
      rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
    have deg : MinThird R (X ∪ Y ∪ Z) := fun v hv => by have := d v hv; omega
    have g : ∀ v ∈ X ∪ Y ∪ Z, (X ∪ Y ∪ Z).card+0 ≤ 3*(out R (X ∪ Y ∪ Z) v).card := deg
    have bnd := indegree_fifteen o f g (by omega) (zs hz)
    have eq : (out (flip R) (X ∪ Y ∪ Z) z).card =
        (out (flip R) X z).card+(out (flip R) Y z).card+(out (flip R) Z z).card := by
      unfold out
      rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
        filter_union,card_union_of_disjoint (disjoint_filter_filter xy)]
    apply ratio_point pol sx sy t (pair z hz) (split z (zs hz)) bx.1 by'.1
      (by omega) _ _ _ _ bx.2 by'.2 _ mix rev
    · intro hd
      have := pair_cap xv yv zs o f d rfl tz gy hz hd
      omega
    · intro hb
      have := pair_cap yv xv zs o f d (by rw [union_comm Y X]) tz gx hz hb
      omega
    · intro h
      exact quarter_profile o f xv tx gx (zs hz) (by omega)
    · rintro (h|h)
      · exact quarter_profile o f yv ty gy (zs hz) (by omega)
      exact quarter_eight o f yv ty gy h (by omega) (zs hz)
    · intro large pd py
      by_cases h : 7*((out R Y z).card+(out (flip R) Y z).card) ≤ 5*Y.card
      · exact .inl h
      have gap : Gap R (out R Y z) (out (flip R) Y z) := by
        constructor
        · refine disjoint_left.mpr fun w hw hw' => ?_
          obtain ⟨wy,zw⟩ := mem_filter.mp hw
          exact o z (zs hz) w (yv wy) zw (mem_filter.mp hw').2
        intro w hw v hv wv
        obtain ⟨wy,zw⟩ := mem_filter.mp hw
        obtain ⟨vy,vz⟩ := mem_filter.mp hv
        exact f z (zs hz) w (yv wy) v (yv vy) zw wv vz
      exact .inr (five_sevenths (o.sub yv) (f.sub yv) ty gy sy (by omega) (by omega) large
        (filter_subset _ _) (filter_subset _ _) gap (card_pos.mp pd) (card_pos.mp py)
        (Nat.lt_of_not_ge h))
  have ub := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) point
  simp only [sum_add_distrib, ← mul_sum, sum_const_nat (fun _ _ => rfl),tz] at ub
  have : (∑ z ∈ Z, (out R Z z).card) = ∑ z ∈ Z, (out (flip R) Z z).card :=
    double_count Z Z R
  omega

end Remainder

/-- In a triangle-free counterexample with two vertex-transitive
interiors of defects one and two and three remaining vertices, the
internal degrees must satisfy both inequalities. -/
theorem double_ratio_bound (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) : r < 2*s+5 ∧ s < 2*r+2 := by
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  constructor
  · by_contra! bad
    exact Remainder.ratio_impossible (D := 4*X.card+4*Y.card)
      xy rest o f d tx ty gx gy sx sy tz rfl (.inl ⟨rfl,bad,rfl⟩)
  by_contra! bad
  rw [union_comm X Y] at rest o f d
  rw [Nat.add_comm r s] at d
  exact Remainder.ratio_impossible (D := 5*Y.card+2*X.card)
    xy.symm rest o f d ty tx gy gx sy sx tz rfl (.inr ⟨rfl,bad,rfl⟩)

/-- A coarser form of the two inequalities. -/
theorem ratio_bound (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) : 3*r < 7*s+15 ∧ 3*s < 7*r+4 := by
  have := double_ratio_bound xy rest o deg tx ty gx gy sx sy tz f
  omega

end CH
#print axioms CH.double_ratio_bound
#print axioms CH.ratio_bound
