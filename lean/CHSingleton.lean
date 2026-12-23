import CHBalance

/-!
# Two tight vertex-transitive parts and one or two extra vertices

The edges between all parts and inside the remainder are arbitrary. If the
remainder has size t in {1,2}, the minimum outdegree is at least r+s+t.
Counting X → Y forces many arcs into the remainder. For each extra vertex,
one of the two parts receives many of its arcs, bounding the opposite flow.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s t : ℕ}

private lemma degrees_split (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (mx : X.card = 3*r+1) (my : Y.card = 3*s+1) (mz : Z.card = t) (ht : t ≤ 2)
    (d : MinThird R (X ∪ Y ∪ Z)) {v : α} (hv : v ∈ X ∪ Y ∪ Z) :
    r + s + t ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
  have h := d v hv
  rw [card_union_of_disjoint rest, card_union_of_disjoint xy, mx, my, mz] at h
  unfold out at h ⊢
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
    filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
  omega

/-- Lower bound for the number of edges received by the remainder.
The count of edges from X to Y occurs on both sides and cancels. -/
private lemma into_rest (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (mx : X.card = 3*r+1) (my : Y.card = 3*s+1) (mz : Z.card = t) (ht : t ≤ 2)
    (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (tx : VT R X) (gx : Reg R X r) (gy : Reg R Y s) :
    (3*r+1) * (s+t) + (3*s+1) * t ≤ (3*s+1) * (r+1) +
      ∑ z ∈ Z, ((out (flip R) X z).card + (out (flip R) Y z).card) := by
  have sx : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have sy : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have lo (x : α) (hx : x ∈ X) :
      s+t ≤ (out R Y x).card + (out R Z x).card := by
    have a := degrees_split xy rest mx my mz ht d (sx hx)
    rw [(gx x hx).1] at a
    omega
  have hi (y : α) (hy : y ∈ Y) :
      (out (flip R) X y).card + t ≤ r+1 + (out R Z y).card := by
    have a := degrees_split xy rest mx my mz ht d (sy hy)
    rw [(gy y hy).1] at a
    have cap : (out R Z y).card ≤ Z.card := card_le_card (filter_subset _ _)
    have b := balance_part mx (by decide) sx o f tx gx (sy hy) (by omega)
    omega
  have cross (A B : Finset α) :
      (∑ x ∈ A, (out R B x).card) = ∑ y ∈ B, (out (flip R) A y).card :=
    double_count A B R
  have l := sum_le_sum lo
  have h := sum_le_sum hi
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib, mx, cross X Y, cross X Z] at l
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl), my, cross Y Z] at h
  rw [sum_add_distrib]
  omega

/-- If z sends many arcs into Y, an out-neighbor there must send at least
r+1 arcs to X, missing all of z's in-neighbors in X. -/
private lemma from_rest (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (mx : X.card = 3*r+1) (my : Y.card = 3*s+1) (mz : Z.card = t) (ht : t ≤ 2)
    (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (ty : VT R Y) (gy : Reg R Y s) {z : α} (hz : z ∈ Z)
    (high : s + 1 ≤ (out R Y z).card) :
    (out (flip R) X z).card + (out (flip R) Y z).card ≤ 2*r+s := by
  have sx : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have sy : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv := mem_union_right (X ∪ Y) hz
  have b := balance_part my (by decide) sy o f ty gy zv (by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (out R Y z).card by omega)
  obtain ⟨hy, e⟩ := mem_filter.mp hy
  have a := degrees_split xy rest mx my mz ht d (sy hy)
  rw [(gy y hy).1] at a
  have cap : (out R Z y).card < Z.card := by
    apply card_lt_card
    exact (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨z, hz, fun h => o z zv y (sy hy) e (mem_filter.mp h).2⟩
  have di : Disjoint (out R X y) (out (flip R) X z) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨hx, ey⟩ := mem_filter.mp hx
    exact f z zv y (sy hy) x (sx hx) e ey (mem_filter.mp hx').2
  have bound : (out R X y ∪ out (flip R) X z).card ≤ X.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint di] at bound
  omega

private lemma extra_high (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (mx : X.card = 3*r+1) (my : Y.card = 3*s+1) (mz : Z.card = t) (ht : t ≤ 2)
    (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z)) {z : α} (hz : z ∈ Z) :
    s+1 ≤ (out R Y z).card ∨ r+1 ≤ (out R X z).card := by
  have zv := mem_union_right (X ∪ Y) hz
  have a := degrees_split xy rest mx my mz ht d zv
  have cap : (out R Z z).card < Z.card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z, hz, fun h => ?_⟩
    have e := (mem_filter.mp h).2
    exact o z zv z zv e e
  omega

private lemma one_high (xy : Disjoint X Y) {z : α} (rest : Disjoint (X ∪ Y) {z})
    (mx : X.card = 3*r+1) (my : Y.card = 3*s+1)
    (o : Oriented R (X ∪ Y ∪ {z})) (d : MinThird R (X ∪ Y ∪ {z}))
    (f : Free R (X ∪ Y ∪ {z})) (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (high : s+1 ≤ (out R Y z).card) : False := by
  have lower := into_rest xy rest mx my (card_singleton z) (by decide) o d f tx gx gy
  rw [sum_singleton] at lower
  have upper := from_rest xy rest mx my (card_singleton z) (by decide) o d f ty gy
    (mem_singleton_self z) high
  linarith only [lower, upper]

/-- Two parts of orders 3r+1 and 3s+1 with transitive induced graphs of
degrees r and s, together with an arbitrary additional vertex. -/
theorem triangle_singleton {z : α} (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) {z})
    (mx : X.card = 3*r+1) (my : Y.card = 3*s+1)
    (o : Oriented R (X ∪ Y ∪ {z})) (d : MinThird R (X ∪ Y ∪ {z}))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s) :
    ¬ Free R (X ∪ Y ∪ {z}) := by
  intro f
  rcases extra_high xy rest mx my (card_singleton z) (by decide) o d (mem_singleton_self z)
    with hy | hx
  · exact one_high xy rest mx my o d f tx ty gx gy hy
  rw [union_comm X Y] at rest o d f
  exact one_high xy.symm rest my mx o d f ty tx gy gx hx

/-- The conclusion also holds with two extra vertices. Even the relation
induced on that pair is arbitrary subject to orientation. -/
theorem triangle_two_extra (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (mx : X.card = 3*r+1) (my : Y.card = 3*s+1) (mz : Z.card = 2)
    (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have lower := into_rest xy rest mx my mz le_rfl o d f tx gx gy
  have cap (z : α) (hz : z ∈ Z) :
      (out (flip R) X z).card + (out (flip R) Y z).card ≤ 2*r+2*s := by
    rcases extra_high xy rest mx my mz le_rfl o d hz with hy | hx
    · have h := from_rest xy rest mx my mz le_rfl o d f ty gy hz hy
      omega
    rw [union_comm X Y] at rest o d f
    have h := from_rest xy.symm rest my mx mz le_rfl o d f tx gx hz hx
    omega
  have upper := sum_le_sum cap
  rw [sum_const_nat (fun _ _ => rfl), mz] at upper
  linarith only [lower, upper]

end CH

#print axioms CH.triangle_singleton
#print axioms CH.triangle_two_extra
