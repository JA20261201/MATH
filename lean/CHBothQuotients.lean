import CHBothFail

/-!
# Two forced decompositions for three extra vertices

In the only possible order of the two defects, the second quotient
can always be chosen with degree at most 22. Thus full expansion on
either side suffices, and so does a purely arithmetic test on the
order of the second side. The lower order range is handled separately
by the finite-order theorem.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH
namespace Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {r s : ℕ}

/-- The two decompositions need not be respected by the arcs between parts. -/
def TwoQuotients (R : α → α → Prop) (X Y : Finset α) (r s : ℕ) : Prop :=
  Candidate X.card Y.card ∧ X.card = 3*r+1 ∧ Y.card = 3*s+2 ∧
    (∃ P a k, LexPartition R X P r 1 a k ∧ 4 ∣ 3*a+1) ∧
    (∃ P a k, LexPartition R Y P s 2 a k ∧ k ≤ 22)

theorem both_quotients (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (tz : Z.card = 3) (f : Free R (X ∪ Y ∪ Z)) (large : 63 ≤ X.card+Y.card)
    (h : Residual R X Y Z r s) : TwoQuotients R X Y r s := by
  have cand := candidate_of_residual xy rest o deg tx ty gx gy tz f large h
  obtain ⟨sx,sy,special,_⟩ := h
  have ratio := double_ratio_bound xy rest o deg tx ty gx gy sx sy tz f
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  refine ⟨cand,sx,sy,?_,?_⟩
  · obtain ⟨y,hy,_,b,c,_⟩ := special
    have gap := vertex_gap o f xv (yv hy)
    have bs : out R X y ⊆ X := filter_subset _ _
    have cs : out (flip R) X y ⊆ X := filter_subset _ _
    have big : (2*X.card+1)*X.card <
        (3*X.card+1)*((out R X y).card+(out (flip R) X y).card) := by
      have eq : 2*X.card+4 = 3*((out R X y).card+(out (flip R) X y).card) := by omega
      linarith only [congrArg (X.card * ·) eq,sx,Nat.zero_le r,
        Nat.zero_le ((out R X y).card+(out (flip R) X y).card)]
    obtain ⟨P,a,k,l,kl,_,test⟩ := quotient_with_test (j := X.card)
      (o.sub xv) (f.sub xv) tx gx sx (by decide) (by decide) (by omega)
      bs cs gap (card_pos.mp (by omega)) (card_pos.mp (by omega)) big
    obtain ⟨w,dw⟩ := test bs cs gap (by omega) (by omega)
    refine ⟨P,a,k,l,w,Nat.eq_of_mul_eq_mul_left (show 0 < 3*k+1 by omega) ?_⟩
    calc
      (3*k+1)*(3*a+1) = X.card := by rw [sx,l.degree]; ring
      _ = (3*k+1)*(4*w) := by rw [dw]; ring
  by_cases n : 350 ≤ Y.card
  · obtain ⟨z,hz,d,y,big⟩ := second_contact xy rest o deg tx ty gx gy sx sy tz f n
    obtain ⟨P,a,k,l,_,ku,_⟩ := quotient_with_test (j := 23)
      (B := out R Y z) (C := out (flip R) Y z) (o.sub yv) (f.sub yv) ty gy sy
      (by decide) (by decide) (by omega) (filter_subset _ _) (filter_subset _ _)
      (vertex_gap o f yv (zv hz)) (card_pos.mp d) (card_pos.mp y) big
    exact ⟨P,a,k,l,by omega⟩
  obtain ⟨P,a,k,l⟩ := nonexpanding_lex (o.sub yv) (f.sub yv) ty gy sy (by decide)
    (by decide) (second_nonexpanding xy rest o deg tx ty gx gy sx sy tz f large special)
  refine ⟨P,a,k,l,?_⟩
  have := l.inner_pos
  have := Nat.mul_le_mul_left k (show 5 ≤ 3*a+2 by omega)
  have := l.degree
  omega

/-- The test uses a proper divisor of the order congruent to one modulo three. -/
def Possible (m n : ℕ) : Prop :=
  Candidate m n ∧ ∃ k a : ℕ, 1 ≤ k ∧ k ≤ 22 ∧ 1 ≤ a ∧ n = (3*k+1)*(3*a+2)

theorem TwoQuotients.possible (q : TwoQuotients R X Y r s) : Possible X.card Y.card := by
  obtain ⟨cand,_,sy,_,P,a,k,l,ku⟩ := q
  exact ⟨cand,k,a,l.outer_pos,ku,l.inner_pos,by rw [sy,l.degree]; ring⟩

end Remainder

open Remainder
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α} {r s : ℕ}

theorem three_extra_quotients
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (large : 63 ≤ X.card+Y.card) (f : Free R (X ∪ Y ∪ Z)) :
    TwoQuotients R X Y r s ∨ TwoQuotients R Y X s r := by
  rcases three_extra_reduction xy rest nx ny tz o deg tx ty gx gy f with h|h
  · exact .inl (both_quotients xy rest o deg tx ty gx gy tz f large h)
  rw [union_comm X Y] at rest o deg f
  exact .inr (both_quotients xy.symm rest o deg ty tx gy gx tz f (by omega) h)

theorem triangle_three_extra_one_expands
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (large : 63 ≤ X.card+Y.card) (exp : Expands R X r ∨ Expands R Y s) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  rcases three_extra_quotients xy rest nx ny tz o deg tx ty gx gy large f with h|h
  · obtain ⟨_,_,_,⟨_,_,_,p,_⟩,_,_,_,q,_⟩ := h
    exact exp.elim p.nonexpanding q.nonexpanding
  obtain ⟨_,_,_,⟨_,_,_,p,_⟩,_,_,_,q,_⟩ := h
  exact exp.elim q.nonexpanding p.nonexpanding

theorem triangle_three_extra_prime
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (large : 63 ≤ X.card+Y.card)
    (pr : Nat.Prime X.card ∨ Nat.Prime Y.card) : ¬ Free R (X ∪ Y ∪ Z) := by
  obtain ⟨r,gx⟩ := tx.reg
  obtain ⟨s,gy⟩ := ty.reg
  exact triangle_three_extra_one_expands xy rest nx ny tz o deg tx ty gx gy large
    (pr.imp (fun p => expands_prime p (o.sub (subset_union_left.trans subset_union_left)) tx gx)
      (fun p => expands_prime p (o.sub (subset_union_right.trans subset_union_left)) ty gy))

theorem triangle_three_extra_test
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (large : 63 ≤ X.card+Y.card)
    (orders : ¬ Possible X.card Y.card ∧ ¬ Possible Y.card X.card) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  obtain ⟨r,gx⟩ := tx.reg
  obtain ⟨s,gy⟩ := ty.reg
  intro f
  rcases three_extra_quotients xy rest nx ny tz o deg tx ty gx gy large f with h|h
  · exact orders.1 h.possible
  exact orders.2 h.possible

/-- Both blocks can fail full expansion in this family. The argument
only uses the two orders and vertex transitivity of the interiors. -/
theorem triangle_four_five {q : ℕ}
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (tz : Z.card = 3) (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (mx : X.card = 4*q) (ny : Y.card = 5*q)
    (big : 7 ≤ q) (odd : ¬ 2 ∣ q) (seven : ¬ 7 ∣ q) (thirteen : ¬ 13 ∣ q) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  refine triangle_three_extra_divisors xy rest (card_pos.mp (by omega)) (card_pos.mp (by omega))
    tz o deg tx ty (by omega) ⟨?_,?_⟩
  · rintro ⟨_,_,_,_,_,k,kl,ku,div⟩
    rw [ite_eq_right (by omega)] at div
    rcases show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega with e|e|e|e <;>
      subst k <;> omega
  rintro ⟨h,_⟩
  omega

theorem Remainder.Possible.lower {m n : ℕ} (h : Remainder.Possible m n) (sum : 63 ≤ m+n) : 28 ≤ m ∧ 28 ≤ n := by
  obtain ⟨⟨a,b,c,d,_,_⟩,k,j,kl,_,jl,eq⟩ := h
  have width : 5 ≤ 3*j+2 := by omega
  by_cases long : 2 ≤ k
  · have := Nat.mul_le_mul (show 7 ≤ 3*k+1 by omega) width
    omega
  rw [show k = 1 by omega] at eq
  omega

/-- The order filter leaves exactly one ordered pair at total order 66. -/
theorem Remainder.possible_at_66 {m n : ℕ} (sum : m+n = 63) :
    Remainder.Possible m n ↔ m = 28 ∧ n = 35 := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := h.lower (by omega)
    have := h.1.1
    omega
  rintro ⟨rfl,rfl⟩
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,2,by decide,by decide,
    .inl (by decide)⟩,2,1,by decide,by decide,by decide,by decide⟩

theorem triangle_three_extra_small_interior
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (size : 63 ≤ X.card+Y.card)
    (small : X.card < 28 ∨ Y.card < 28) : ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  refine triangle_three_extra_test xy rest nx ny tz o deg tx ty size ⟨?_,?_⟩ f
  · intro h
    have := h.lower size
    omega
  intro h
  have := h.lower (by omega)
  omega

/-- The first possible order forces two seven-vertex quotients. -/
theorem Remainder.TwoQuotients.at_66 (h : Remainder.TwoQuotients R X Y r s)
    (sum : X.card+Y.card = 63) :
    X.card = 28 ∧ Y.card = 35 ∧ r = 9 ∧ s = 11 ∧
      (∃ P, LexPartition R X P r 1 1 2) ∧ (∃ Q, LexPartition R Y Q s 2 1 2) := by
  obtain ⟨mx,ny⟩ := (Remainder.possible_at_66 sum).mp h.possible
  obtain ⟨_,sx,sy,⟨P,a,k,p,div⟩,Q,b,j,q,_⟩ := h
  have := p.inner_pos
  have := q.inner_pos
  have := p.outer_pos
  have := q.outer_pos
  have := p.degree
  have := q.degree
  have := Nat.mul_le_mul_left k (show 4 ≤ 3*a+1 by omega)
  have := Nat.mul_le_mul_left j (show 5 ≤ 3*b+2 by omega)
  refine ⟨mx,ny,by omega,by omega,⟨P,?_⟩,Q,?_⟩
  · rcases show k = 1 ∨ k = 2 by omega with e|e <;> subst k
    · omega
    rwa [show a = 1 by omega] at p
  rcases show j = 1 ∨ j = 2 by omega with e|e <;> subst j
  · omega
  rwa [show b = 1 by omega] at q

end CH

#print axioms CH.Remainder.both_quotients
#print axioms CH.three_extra_quotients
#print axioms CH.triangle_three_extra_one_expands
#print axioms CH.triangle_three_extra_prime
#print axioms CH.triangle_three_extra_test

#print axioms CH.triangle_four_five
#print axioms CH.Remainder.TwoQuotients.at_66
#print axioms CH.Remainder.possible_at_66
#print axioms CH.triangle_three_extra_small_interior
