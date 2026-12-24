import CHProfiles
import CHWitnessCount
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two consecutive blocks in a directed four-cycle

Suppose almost all of two consecutive blocks send to a vertex `z`.
For a vertex reached by `z`, a high number of incoming edges from the
four blocks forces many outgoing edges into a specific block. The
estimate uses a cut inside just one block.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder
variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V J₀ J₁ J₂ J₃ : Finset α} {r s a h : ℕ} {x z : α}

/-- Four equally sized blocks with complete forward arcs along the cycle.
Only the first block needs an internal transitivity hypothesis. -/
structure Window (R : α → α → Prop) (Y J₀ J₁ J₂ J₃ : Finset α) (a h : ℕ) : Prop where
  cover : J₀ ∪ J₁ ∪ (J₂ ∪ J₃) = Y
  d01 : Disjoint J₀ J₁
  d23 : Disjoint J₂ J₃
  ds : Disjoint (J₀ ∪ J₁) (J₂ ∪ J₃)
  sz0 : J₀.card = h
  sz1 : J₁.card = h
  sz2 : J₂.card = h
  sz3 : J₃.card = h
  form : h = 3*a+2
  tr : VT R J₀
  reg : Reg R J₀ a
  e01 : ∀ u ∈ J₀, ∀ v ∈ J₁, R u v
  e12 : ∀ u ∈ J₁, ∀ v ∈ J₂, R u v
  e23 : ∀ u ∈ J₂, ∀ v ∈ J₃, R u v
  e30 : ∀ u ∈ J₃, ∀ v ∈ J₀, R u v

namespace Window

private theorem split (w : Window R Y J₀ J₁ J₂ J₃ a h) (T : α → α → Prop) (v : α) :
    (out T Y v).card = (out T J₀ v).card + (out T J₁ v).card +
      ((out T J₂ v).card + (out T J₃ v).card) := by
  unfold out
  rw [← w.cover, filter_union, card_union_of_disjoint (disjoint_filter_filter w.ds),
    filter_union, card_union_of_disjoint (disjoint_filter_filter w.d01),
    filter_union, card_union_of_disjoint (disjoint_filter_filter w.d23)]

omit [DecidableEq α] in
private theorem separate {A B : Finset α} (f : Free R V) (hx : x ∈ V)
    (av : A ⊆ V) (bv : B ⊆ V) (e : ∀ u ∈ A, ∀ v ∈ B, R u v) :
    (out R A x).card = 0 ∨ (out (flip R) B x).card = 0 := by
  by_contra! bad
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_ne_zero bad.1)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero bad.2)
  obtain ⟨ua,xu⟩ := mem_filter.mp hu
  obtain ⟨vb,vx⟩ := mem_filter.mp hv
  exact f x hx u (av ua) v (bv vb) xu (e u ua v vb) vx

/-- Every missing incoming edge relative to degree `s` costs at most
two outgoing edges in block one. -/
theorem local_bound (w : Window R Y J₀ J₁ J₂ J₃ a h) (sy : s = h+a)
    (o : Oriented R V) (f : Free R V) (yv : Y ⊆ V) (hx : x ∈ V) (hz : z ∈ V)
    (zx : R z x) (ps : s ≤ (out R Y x).card)
    (miss : ((J₂ ∪ J₃) \ out (flip R) Y z).card < a) :
    3*a ≤ (out R J₁ x).card + 2*(s - (out (flip R) Y x).card) := by
  have j01 : J₀ ∪ J₁ ⊆ V := by apply Subset.trans _ yv; rw [← w.cover]; exact subset_union_left
  have j23 : J₂ ∪ J₃ ⊆ V := by apply Subset.trans _ yv; rw [← w.cover]; exact subset_union_right
  have j0 : J₀ ⊆ V := subset_union_left.trans j01
  have j1 : J₁ ⊆ V := subset_union_right.trans j01
  have j2 : J₂ ⊆ V := subset_union_left.trans j23
  have j3 : J₃ ⊆ V := subset_union_right.trans j23
  have sub : out R (J₂ ∪ J₃) x ⊆ (J₂ ∪ J₃) \ out (flip R) Y z := by
    intro u hu
    obtain ⟨um,xu⟩ := mem_filter.mp hu
    exact mem_sdiff.mpr ⟨um, fun uz => f z hz x hx u (j23 um) zx xu (mem_filter.mp uz).2⟩
  have small := (card_le_card sub).trans_lt miss
  have eq : (out R (J₂ ∪ J₃) x).card = (out R J₂ x).card + (out R J₃ x).card := by
    unfold out
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter w.d23)]
  rw [eq] at small
  have p := w.split R x
  have q := w.split (flip R) x
  have hi {T : α → α → Prop} {J : Finset α} (sz : J.card = h) : (out T J x).card ≤ h :=
    (card_le_card (filter_subset _ _)).trans_eq sz
  have p0 := hi (T := R) w.sz0
  have p1 := hi (T := R) w.sz1
  have q0 := hi (T := flip R) w.sz0
  have q3 := hi (T := flip R) w.sz3
  have q1 := (separate f hx j0 j1 w.e01).resolve_left (by omega)
  have q2 := (separate f hx j1 j2 w.e12).resolve_left (by omega)
  have cut := cut_profile o f j0 w.tr w.reg hx
  have := w.form
  have := w.sz0
  have := w.sz3
  rcases separate f hx j2 j3 w.e23 with p2 | q3'
  · rcases separate f hx j3 j0 w.e30 with p3 | q0'
    · have := cut.2
      omega
    have cap := gap_card (show out R J₃ x ⊆ J₃ from filter_subset _ _)
      (show out (flip R) J₃ x ⊆ J₃ from filter_subset _ _) (vertex_gap o f j3 hx)
    omega
  have := cut.1
  omega

/-- Sum the local estimate over the vertices of the first part reached by
`z`. The indegree bound in that part controls the total into block one. -/
theorem total_bound (w : Window R Y J₀ J₁ J₂ J₃ a h) (sy : s = h+a)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (tz : Z.card = 3) (hz : z ∈ Z)
    (miss : ((J₂ ∪ J₃) \ out (flip R) Y z).card < a) :
    (out R X z).card * (3*a) ≤
      h*(r+1) + 2*(∑ x ∈ out R X z, (s - (out (flip R) Y x).card)) := by
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have j1 : J₁ ⊆ Y := by rw [← w.cover]; exact subset_union_right.trans subset_union_left
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) :
      r+s+2 ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
    have h := d v hv
    unfold out at h
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h
  have lo (x : α) (hx : x ∈ out R X z) :
      3*a ≤ (out R J₁ x).card + 2*(s - (out (flip R) Y x).card) := by
    obtain ⟨hx,zx⟩ := mem_filter.mp hx
    have fewer : (out R Z x).card < Z.card := by
      apply card_lt_card
      refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z,hz,fun e => ?_⟩
      exact o z (zv hz) x (xv hx) zx (mem_filter.mp e).2
    have := split x (xv hx)
    have := (gx x hx).1
    exact w.local_bound sy o f yv (xv hx) (zv hz) zx (by omega) miss
  have hi (y : α) (hy : y ∈ J₁) : (out (flip R) (out R X z) y).card ≤ r+1 := by
    by_cases none : (out (flip R) (out R X z) y).card = 0
    · omega
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero none)
    obtain ⟨hx,xy'⟩ := mem_filter.mp hx
    obtain ⟨hx,zx⟩ := mem_filter.mp hx
    have fewer : (out R Z y).card < Z.card := by
      apply card_lt_card
      refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z,hz,fun e => ?_⟩
      exact f z (zv hz) x (xv hx) y (yv (j1 hy)) zx xy' (mem_filter.mp e).2
    have := split y (yv (j1 hy))
    have := (gy y (j1 hy)).1
    have := (cut_profile o f xv tx gx (yv (j1 hy))).2
    have sub : out (flip R) (out R X z) y ⊆ out (flip R) X y :=
      filter_subset_filter _ (filter_subset _ _)
    have := card_le_card sub
    omega
  have l := sum_le_sum lo
  have u := sum_le_sum hi
  have cross : (∑ x ∈ out R X z, (out R J₁ x).card) =
      ∑ y ∈ J₁, (out (flip R) (out R X z) y).card :=
    double_count (out R X z) J₁ R
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib, ← mul_sum, cross] at l
  rw [sum_const_nat (fun _ _ => rfl), w.sz1] at u
  exact l.trans (Nat.add_le_add_right u _)

private theorem sizes (w : Window R Y J₀ J₁ J₂ J₃ a h) (sy : s = h+a) :
    Y.card = 4*h ∧ Y.card = 3*s+2 := by
  rw [← w.cover, card_union_of_disjoint w.ds, card_union_of_disjoint w.d01,
    card_union_of_disjoint w.d23, w.sz0, w.sz1, w.sz2, w.sz3]
  have := w.form
  omega

/-- Keep the number of exceptional vertices in `X` explicit in the estimate. -/
theorem load_bound (w : Window R Y J₀ J₁ J₂ J₃ a h) (sy : s = h+a)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (tz : Z.card = 3) (hz : z ∈ Z)
    (miss : ((J₂ ∪ J₃) \ out (flip R) Y z).card < a)
    (budget : 4*(fromPart R X Z + fromPart R Y Z) ≤ 5*(X.card + Y.card)) :
    3*(out R X z).card*Y.card + 8*Y.card ≤
      X.card*Y.card + 14*X.card + 24*(witnesses R Y X Z s 2).card +
        24*(out R X z).card := by
  obtain ⟨nn,ny⟩ := w.sizes sy
  have main := w.total_bound sy xy rest o f d tx gx gy sx tz hz miss
  have loss_le : (∑ x ∈ out R X z, (s - (out (flip R) Y x).card)) ≤ loss R Y X s 2 := by
    unfold loss
    simp only [Nat.add_sub_cancel]
    exact sum_le_sum_of_subset (show out R X z ⊆ X from filter_subset _ _)
  rw [union_comm X Y] at rest o f d
  rw [Nat.add_comm r s] at d
  have cost := witness_count xy.symm rest o f d ty gy gx ny (by omega) tz (by decide) (by decide)
  rw [ite_eq_right (by decide)] at cost
  have combined : 12*loss R Y X s 2 + 5*Y.card ≤
      7*X.card + 12*(witnesses R Y X Z s 2).card := by omega
  have form := w.form
  rw [sx,nn] at combined ⊢
  rw [form] at combined main ⊢
  linarith only [combined,main,loss_le]

/-- An explicit bound for a vertex reaching at least a third of `X`.
The assumed upper bound on the number of edges into `Z` includes equality. -/
theorem budget_bound (w : Window R Y J₀ J₁ J₂ J₃ a h) (sy : s = h+a)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (tz : Z.card = 3) (hz : z ∈ Z)
    (miss : ((J₂ ∪ J₃) \ out (flip R) Y z).card < a)
    (budget : 4*(fromPart R X Z + fromPart R Y Z) ≤ 5*(X.card + Y.card))
    (many : X.card ≤ 3*(out R X z).card) :
    3*(out R X z).card*Y.card + 8*Y.card ≤
      X.card*Y.card + 26*X.card + 12*(out R X z).card := by
  have main := w.load_bound sy xy rest o f d tx ty gx gy sx tz hz miss budget
  have sub := card_le_card (witness_subset (R := R) (X := Y) (Y := X) (r := s) (u := 2) tz hz)
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have zv : z ∈ X ∪ Y ∪ Z := mem_union_right _ hz
  have cut := (cut_profile o f xv tx gx zv).2
  have cap : (out R X z).card + 2*(witnesses R Y X Z s 2).card ≤ X.card := by omega
  omega

/-- Large four-cycle blocks rule out reaching five twelfths of `X`
under the same edge budget. No lower bound on the order of `X` is needed. -/
theorem exclusion (w : Window R Y J₀ J₁ J₂ J₃ a h) (sy : s = h+a)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (tz : Z.card = 3) (hz : z ∈ Z)
    (miss : ((J₂ ∪ J₃) \ out (flip R) Y z).card < a)
    (budget : 4*(fromPart R X Z + fromPart R Y Z) ≤ 5*(X.card + Y.card))
    (large : 120 ≤ Y.card) :
    12*(out R X z).card < 5*X.card := by
  by_contra! many
  have bound := w.budget_bound sy xy rest o f d tx ty gx gy sx tz hz miss budget (by omega)
  have prod' := Nat.mul_le_mul_right Y.card many
  have slack : 12*(out R X z).card*4 + 5*X.card*Y.card ≤
      12*(out R X z).card*Y.card + 5*X.card*4 := by
    have := Nat.mul_le_mul_left (12*(out R X z).card - 5*X.card) (show 4 ≤ Y.card by omega)
    rw [Nat.sub_mul, Nat.sub_mul] at this
    omega
  have scaled := Nat.mul_le_mul_left X.card large
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have pair := pair_cap yv xv zv o f d (by rw [union_comm Y X]) tz gx hz (by omega)
  have e := (w.sizes sy).2
  have cost := witness_count xy rest o f d tx gx gy sx (by omega) tz (by decide) (by decide)
  rw [ite_eq_left rfl] at cost
  have sub := card_le_card (witness_subset (R := R) (X := X) (Y := Y) (r := r) (u := 1) tz hz)
  have ratio : X.card < 8*Y.card := by omega
  linarith only [bound,slack,ratio,scaled]

/-- If an exceptional vertex in `X` exists, the order of `Y` is a
multiple of five. Otherwise the term for exceptional vertices vanishes,
so the exclusion already holds for every possible order above eighty. -/
theorem exclusion_of_order (w : Window R Y J₀ J₁ J₂ J₃ a h) (sy : s = h+a)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (tz : Z.card = 3) (hz : z ∈ Z)
    (miss : ((J₂ ∪ J₃) \ out (flip R) Y z).card < a)
    (budget : 4*(fromPart R X Z + fromPart R Y Z) ≤ 5*(X.card + Y.card))
    (large : 80 < Y.card) :
    12*(out R X z).card < 5*X.card := by
  obtain ⟨nn,ny⟩ := w.sizes sy
  have form := w.form
  by_cases big : 120 ≤ Y.card
  · exact w.exclusion sy xy rest o f d tx ty gx gy sx tz hz miss budget big
  have nd : ¬ 5 ∣ Y.card := by omega
  have lower : 92 ≤ Y.card := by omega
  by_contra! many
  have bound := w.load_bound sy xy rest o f d tx ty gx gy sx tz hz miss budget
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have pair := pair_cap yv xv zv o f d (by rw [union_comm Y X]) tz gx hz (by omega)
  have cost := witness_count xy rest o f d tx gx gy sx (by omega) tz (by decide) (by decide)
  rw [ite_eq_left rfl] at cost
  have sub := card_le_card (witness_subset (R := R) (X := X) (Y := Y) (r := r) (u := 1) tz hz)
  have ratio : X.card < 8*Y.card := by omega
  have none : (witnesses R Y X Z s 2).card = 0 := by
    by_contra ne
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨hx,_,p,q⟩ := mem_filter.mp hx
    exact nd (divisor_gap (B := out R Y x) (C := out (flip R) Y x)
      (o.sub yv) (f.sub yv) ty gy ny (by decide) (by decide)
      (filter_subset _ _) (filter_subset _ _) (vertex_gap o f yv (xv hx)) (by omega) (by omega))
  rw [none] at bound
  have prod := Nat.mul_le_mul_right Y.card many
  have slack : 12*(out R X z).card*8 + 5*X.card*Y.card ≤
      12*(out R X z).card*Y.card + 5*X.card*8 := by
    have := Nat.mul_le_mul_left (12*(out R X z).card - 5*X.card) (show 8 ≤ Y.card by omega)
    rw [Nat.sub_mul, Nat.sub_mul] at this
    omega
  have scaled := Nat.mul_le_mul_left X.card lower
  linarith only [bound,slack,ratio,scaled]

end Window
end CH.Remainder

#print axioms CH.Remainder.Window.local_bound
#print axioms CH.Remainder.Window.total_bound
#print axioms CH.Remainder.Window.load_bound
#print axioms CH.Remainder.Window.budget_bound
#print axioms CH.Remainder.Window.exclusion
#print axioms CH.Remainder.Window.exclusion_of_order
