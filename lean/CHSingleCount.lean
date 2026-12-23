import CHParts

/-!
# Counting arcs into an arbitrary remainder

Given a pointwise bound derived from the separation inequality inside X,
counting the arcs from X to Y in both directions forces a lower bound on
the total indegree of the remainder. The internal degrees of X and Y and
the global outdegree threshold remain independent parameters.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s q : ℕ}

/-- Each arc from Y to Z can increase the bound on the number of arcs
from X to its source by at most one. -/
theorem count_by_vertex_sharp (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) {U : α → ℕ}
    (cap : ∀ y ∈ Y, ∀ b c e : ℕ, e ≤ Z.card → q ≤ (out R Y y).card+b+e →
      (3*(b+c)+6*r+1 < 4*X.card ∨ 2*b+c ≤ X.card ∨ b+2*c ≤ X.card) → c+q ≤ U y+e) :
    X.card*(q-r) + Y.card*q + (∑ z ∈ Z, (out (flip R) Z z).card) ≤
      (∑ y ∈ Y, U y) + ∑ z ∈ Z, (out (flip R) (X ∪ Y ∪ Z) z).card := by
  have sx : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have sy : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have split (v : α) (hv : v ∈ X ∪ Y ∪ Z) :
      q ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
    have h := d v hv
    unfold out at h
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)] at h
    exact h
  have lo (x : α) (hx : x ∈ X) : q-r ≤ (out R Y x).card + (out R Z x).card := by
    have a := split x (sx hx)
    rw [(gx x hx).1] at a
    omega
  have hi (y : α) (hy : y ∈ Y) : (out (flip R) X y).card + q ≤ U y+(out R Z y).card := by
    have a := split y (sy hy)
    have e : (out R Z y).card ≤ Z.card := card_le_card (filter_subset _ _)
    apply cap y hy (out R X y).card _ _ e (by omega)
    have gap : Gap R (out R X y) (out (flip R) X y) := by
      constructor
      · refine disjoint_left.mpr fun u hu hu' => ?_
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        exact o y (sy hy) u (sx ux) yu (mem_filter.mp hu').2
      · intro u hu v hv uv
        obtain ⟨ux,yu⟩ := mem_filter.mp hu
        obtain ⟨vx,vy⟩ := mem_filter.mp hv
        exact f y (sy hy) u (sx ux) v (sx vx) yu uv vy
    by_contra! bad
    exact (not_lt_of_ge bad.1) (cut_sharp (o.sub sx) (f.sub sx) tx gx
      (filter_subset _ _) (filter_subset _ _) gap bad.2.1 bad.2.2)
  have cross (A B : Finset α) :
      (∑ x ∈ A, (out R B x).card) = ∑ y ∈ B, (out (flip R) A y).card :=
    double_count A B R
  have l := sum_le_sum lo
  have h := sum_le_sum hi
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib, cross X Y, cross X Z] at l
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl), cross Y Z] at h
  have bound (z : α) (_ : z ∈ Z) :
      (out (flip R) X z).card + (out (flip R) Y z).card + (out (flip R) Z z).card =
        (out (flip R) (X ∪ Y ∪ Z) z).card := by
    unfold out
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union, card_union_of_disjoint (disjoint_filter_filter xy)]

  have total := sum_congr rfl bound
  rw [sum_add_distrib, sum_add_distrib] at total
  omega

/-- Each arc from Y to Z can increase the bound on the number of arcs
from X to its source by at most one. -/
theorem count_by_vertex (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) {U : α → ℕ}
    (cap : ∀ y ∈ Y, ∀ b c e : ℕ, e ≤ Z.card → q ≤ (out R Y y).card+b+e →
      (3*(b+c)+6*r < 4*X.card ∨ 2*b+c ≤ X.card ∨ b+2*c ≤ X.card) → c+q ≤ U y+e) :
    X.card*(q-r) + Y.card*q + (∑ z ∈ Z, (out (flip R) Z z).card) ≤
      (∑ y ∈ Y, U y) + ∑ z ∈ Z, (out (flip R) (X ∪ Y ∪ Z) z).card := by
  apply count_by_vertex_sharp xy rest o f d tx gx
  intro y hy b c e le qe sep
  exact cap y hy b c e le qe (by omega)

theorem single_count (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) (gy : ∀ y ∈ Y, (out R Y y).card ≤ s) {U : ℕ}
    (cap : ∀ b c e : ℕ, e ≤ Z.card → q ≤ s+b+e →
      (3*(b+c)+6*r < 4*X.card ∨ 2*b+c ≤ X.card ∨ b+2*c ≤ X.card) → c+q ≤ U+e) :
    X.card*(q-r) + Y.card*q ≤ Y.card*U + ∑ z ∈ Z, (out (flip R) (X ∪ Y ∪ Z) z).card := by
  have h := count_by_vertex (U := fun _ => U) xy rest o f d tx gx
    (fun y hy b c e le qe => cap b c e le (by have := gy y hy; omega))
  rw [sum_const_nat (fun _ _ => rfl)] at h
  omega

end CH
#print axioms CH.count_by_vertex_sharp
#print axioms CH.count_by_vertex

#print axioms CH.single_count
