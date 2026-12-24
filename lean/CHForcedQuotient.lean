import CHForcedContact
import CHQuotientSteps

/-!
# A forced small quotient for two transitive parts and three extra vertices

One of the six pairs of incoming and outgoing neighborhoods descends
to a quotient on four, seven, ten or thirteen vertices. In the presence
of an exceptional vertex, a further factor divides the fiber order.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH
namespace Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {r s u : ℕ}

/-- A cut supported on disjoint collections of fibers. -/
def LargeCut (R : α → α → Prop) (X Z : Finset α) (r u factor : ℕ) : Prop :=
  ∃ z ∈ Z, ∃ P a k, LexPartition R X P r u a k ∧ 1 ≤ k ∧ k ≤ 4 ∧
    factor*(3*k+1) ∣ X.card ∧
    let B := out R X z
    let C := out (flip R) X z
    11*X.card < 16*(B.card+C.card) ∧ B.Nonempty ∧ C.Nonempty ∧
    (∀ J ∈ P, (B ∩ J).Nonempty → ¬ (C ∩ J).Nonempty) ∧
    (∃ i, 1 ≤ i ∧ i ≤ 2*k ∧ B.card ≤ i*(3*a+u) ∧ C.card ≤ (2*k+1-i)*(3*a+u))

private theorem large_cut {M : ℕ} (xs : X ⊆ V) (ys : Y ⊆ V) (zs : Z ⊆ V)
    (o : Oriented R V) (f : Free R V) (tx : VT R X) (gx : Reg R X r)
    (sx : X.card = 3*r+u) (lo : 1 ≤ u) (hi : u ≤ 2)
    (bound : 11*X.card ≤ M) (extra : 16*(2*r+u) ≤ M)
    (bad : ¬ contact R X Z M) :
    LargeCut R X Z r u (if 0 < (witnesses R X Y Z r u).card then 3+u else 1) := by
  unfold contact at bad
  push Not at bad
  obtain ⟨z,hz,b,c,big⟩ := bad
  have g := vertex_gap o f xs (zs hz)
  have n := card_pos.mp b
  have p := card_pos.mp c
  have q := quotient_steps (B := out R X z) (C := out (flip R) X z) (o.sub xs) (f.sub xs) tx gx sx lo hi (.inr (by omega))
    (filter_subset _ _) (filter_subset _ _) g n p (by omega)
  split
  next pos =>
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨yy,_,outY,inY⟩ := mem_filter.mp hy
    obtain ⟨P,a,k,l,kl,ku,div,dis,step⟩ := quotient_steps_divisor
      (B := out R X z) (C := out (flip R) X z) (D := out R X y) (E := out (flip R) X y)
      (o.sub xs) (f.sub xs) tx gx sx lo hi (.inr (by omega))
      (filter_subset _ _) (filter_subset _ _) g n p (by omega) (filter_subset _ _)
      (filter_subset _ _) (vertex_gap o f xs (ys yy)) (by omega) (by omega)
    exact ⟨z,hz,P,a,k,l,kl,ku,div,by omega,n,p,dis,step⟩
  obtain ⟨P,a,k,l,kl,ku,dis,step⟩ := q
  refine ⟨z,hz,P,a,k,l,kl,ku,?_,by omega,n,p,dis,step⟩
  rw [one_mul]
  exact ⟨3*a+u,by rw [sx,l.degree]; ring⟩

theorem forced_quotient (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) (large : 63 ≤ X.card+Y.card) :
    LargeCut R X Z r 1 4 ∨ LargeCut R Y Z s 2 (if 7*X.card < 5*Y.card then 5 else 1) := by
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  obtain ⟨h,j⟩ := many_witnesses xy rest o deg tx ty gx gy sx sy tz f large
  have := double_ratio_bound xy rest o deg tx ty gx gy sx sy tz f
  rcases forced_contact xy rest o deg tx ty gx gy sx sy tz f large with bad|bad
  · have q := large_cut xv yv zv o f tx gx sx (by decide) (by decide)
      (by omega) (by omega) bad
    rw [ite_eq_left (by omega)] at q
    exact .inl q
  right
  have q := large_cut yv xv zv o f ty gy sy (by decide) (by decide)
    (by omega) (by omega) bad
  split
  · rw [ite_eq_left (by omega)] at q
    exact q
  obtain ⟨z,hz,P,a,k,l,kl,ku,_,tail⟩ := q
  refine ⟨z,hz,P,a,k,l,kl,ku,?_,tail⟩
  rw [one_mul]
  exact ⟨3*a+2,by rw [sy,l.degree]; ring⟩

/-- Necessary arithmetic conditions in the order with defect one first. -/
def Candidate (m n : ℕ) : Prop :=
  m % 12 = 4 ∧ n % 3 = 2 ∧ m ≤ 2*n+9 ∧ n ≤ 2*m+3 ∧
    (7*m < 5*n → 5 ∣ n) ∧
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧
      (4*(3*k+1) ∣ m ∨ (if 7*m < 5*n then 5 else 1)*(3*k+1) ∣ n))

theorem candidate_of_residual (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (tz : Z.card = 3) (f : Free R (X ∪ Y ∪ Z)) (large : 63 ≤ X.card+Y.card)
    (h : Residual R X Y Z r s) : Candidate X.card Y.card := by
  obtain ⟨sx,sy,⟨_,_,_,_,_,div⟩,_⟩ := h
  have := double_ratio_bound xy rest o deg tx ty gx gy sx sy tz f
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · intro order
    have count := (many_witnesses xy rest o deg tx ty gx gy sx sy tz f large).2
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (witnesses R Y X Z s 2).card by omega)
    obtain ⟨xx,_,b,c⟩ := mem_filter.mp hx
    have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
    have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
    exact divisor_gap (B := out R Y x) (C := out (flip R) Y x)
      (o.sub yv) (f.sub yv) ty gy sy (by decide) (by decide)
      (filter_subset _ _) (filter_subset _ _) (vertex_gap o f yv (xv xx)) (by omega) (by omega)
  rcases forced_quotient xy rest o deg tx ty gx gy sx sy tz f large with q|q
  · obtain ⟨_,_,_,_,k,_,kl,ku,dk,_⟩ := q
    exact ⟨k,kl,ku,.inl dk⟩
  obtain ⟨_,_,_,_,k,_,kl,ku,dk,_⟩ := q
  exact ⟨k,kl,ku,.inr dk⟩

end Remainder

open Remainder
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α}

/-- A sufficient condition involving only the two orders, with no prescribed
cross-arcs, internal expansion or common degree. -/
theorem triangle_three_extra_divisors
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (large : 63 ≤ X.card+Y.card)
    (orders : ¬ Candidate X.card Y.card ∧ ¬ Candidate Y.card X.card) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  obtain ⟨r,gx⟩ := tx.reg
  obtain ⟨s,gy⟩ := ty.reg
  intro f
  rcases three_extra_reduction xy rest nx ny tz o deg tx ty gx gy f with h|h
  · exact orders.1 (candidate_of_residual xy rest o deg tx ty gx gy tz f large h)
  rw [union_comm X Y] at rest o deg f
  exact orders.2 (candidate_of_residual xy.symm rest o deg ty tx gy gx tz f (by omega) h)

end CH

#print axioms CH.Remainder.forced_quotient
#print axioms CH.Remainder.candidate_of_residual
#print axioms CH.triangle_three_extra_divisors
