import CHThreeExtra

/-!
# Counting exceptional vertices, including the unused degree budget

An exceptional vertex attains the one-unit jump in the cut bound.
The same calculation bounds the sum of the deficits in the incoming
cross-degrees. We retain this term for estimates inside a single fiber.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {r s u : ℕ}

def witness (R : α → α → Prop) (X Z : Finset α) (r u : ℕ) (y : α) : Prop :=
  (out R Z y).card = 3 ∧ (out R X y).card+1 = r ∧
    (out (flip R) X y).card = r+u+2

def witnesses (R : α → α → Prop) (X Y Z : Finset α) (r u : ℕ) :=
  Y.filter (witness R X Z r u)

def fromPart (R : α → α → Prop) (X Z : Finset α) :=
  ∑ z ∈ Z, (out (flip R) X z).card

def loss (R : α → α → Prop) (X Y : Finset α) (r u : ℕ) :=
  ∑ y ∈ Y, (r+u-2-(out (flip R) X y).card)

omit [DecidableEq α] in
theorem witness_subset (tz : Z.card = 3) {z : α} (hz : z ∈ Z) :
    witnesses R X Y Z r u ⊆ out (flip R) Y z := by
  intro y hy
  obtain ⟨yy,e,_⟩ := mem_filter.mp hy
  have h : out R Z y = Z := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact mem_filter.mpr ⟨yy,(mem_filter.mp (show z ∈ out R Z y by rwa [h])).2⟩

omit [DecidableEq α] in
theorem witness_load (tz : Z.card = 3) :
    3*(witnesses R X Y Z r u).card ≤ fromPart R Y Z := by
  have h := sum_le_sum fun z hz =>
    card_le_card (witness_subset (R := R) (X := X) (Y := Y) (r := r) (u := u) tz (z := z) hz)
  rw [sum_const_nat (fun _ _ => rfl),tz] at h
  exact h

omit [DecidableEq α] in
theorem vertex_gap (o : Oriented R V) (f : Free R V) (xv : X ⊆ V) {y : α} (hy : y ∈ V) :
    Gap R (out R X y) (out (flip R) X y) := by
  constructor
  · refine disjoint_left.mpr fun v hv h => ?_
    obtain ⟨vx,yv⟩ := mem_filter.mp hv
    exact o y hy v (xv vx) yv (mem_filter.mp h).2
  intro v hv w hw vw
  obtain ⟨vx,yv⟩ := mem_filter.mp hv
  obtain ⟨wx,wy⟩ := mem_filter.mp hw
  exact f y hy v (xv vx) w (xv wx) yv vw wy

set_option maxHeartbeats 1000000 in
theorem witness_count (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+u) (sy : Y.card + u = 3*s+3) (tz : Z.card = 3)
    (lo : 1 ≤ u) (hi : u ≤ 2) :
    (if u = 1 then 4*(X.card+Y.card) else 2*Y.card+5*X.card) + 3*loss R X Y r u ≤
      3*(fromPart R X Z + fromPart R Y Z + (witnesses R X Y Z r u).card) := by
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) :
      r+s+2 ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
    have h := d v hv
    unfold out at h
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h
  have lower (x : α) (hx : x ∈ X) : s+2 ≤ (out R Y x).card + (out R Z x).card := by
    have a := split x (xv hx)
    rw [(gx x hx).1] at a
    omega
  have upper (y : α) (hy : y ∈ Y) :
      (out (flip R) X y).card+2+(r+u-2-(out (flip R) X y).card) ≤
        r+u+(out R Z y).card+(if witness R X Z r u y then 1 else 0) := by
    have := split y (yv hy)
    have := (gy y hy).1
    have : (out R Z y).card ≤ Z.card := card_le_card (filter_subset _ _)
    have cut := (cut_profile o f xv tx gx (yv hy)).2
    split
    · omega
    next no =>
      unfold witness at no
      rcases cut with h|h|h <;> omega
  have cross (A B : Finset α) :
      (∑ x ∈ A, (out R B x).card) = ∑ y ∈ B, (out (flip R) A y).card :=
    double_count A B R
  have l := sum_le_sum lower
  have h := sum_le_sum upper
  rw [sum_const_nat (fun _ _ => rfl),sum_add_distrib,cross X Y,cross X Z] at l
  simp only [sum_add_distrib,sum_const_nat (fun _ _ => rfl),cross Y Z] at h
  unfold loss fromPart witnesses
  rw [filter_card_sum]
  rw [sx] at l
  rcases show u = 1 ∨ u = 2 by omega with eq|eq
  · subst u
    have eq : Y.card = 3*s+2 := by omega
    rw [eq] at h
    rw [ite_eq_left rfl,sx,eq]
    linarith only [l,h]
  subst u
  have eq : Y.card = 3*s+1 := by omega
  rw [eq] at h
  rw [ite_eq_right (by decide),sx,eq]
  linarith only [l,h]

end CH.Remainder

#print axioms CH.Remainder.witness_subset
#print axioms CH.Remainder.witness_load
#print axioms CH.Remainder.witness_count
