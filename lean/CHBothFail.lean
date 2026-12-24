import CHSecondContact
import CHExpandingExact
import CHForcedQuotient

/-!
# Both interiors must have a nontrivial lexicographic decomposition

The first part is already controlled by an exceptional vertex. If the
second part expanded by its degree, no reverse witness could exist.
The adjusted average would force a large cut in a four-cycle and all
the first witnesses would send to a common successor of the center.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {r s : ℕ}

private theorem cut_divisor {z : α}
    (xv : X ⊆ V) (yv : Y ⊆ V) (o : Oriented R V) (f : Free R V)
    (tx : VT R X) (gx : Reg R X r) (sx : X.card = 3*r+1) (large : 16 ≤ X.card)
    (special : Exceptional R X Y Z r 1) (hz : z ∈ V)
    (b : 0 < (out R X z).card) (x : 0 < (out (flip R) X z).card)
    (big : 11*X.card < 16*((out R X z).card+(out (flip R) X z).card)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ 4*(3*k+1) ∣ X.card ∧
      (3*k+1)*((out R X z).card+(out (flip R) X z).card) ≤ (2*k+1)*X.card := by
  obtain ⟨y,hy,_,p,q,_⟩ := special
  obtain ⟨P,a,k,l,kl,ku,div,_,i,_,iu,ib,ic⟩ :=
    quotient_steps_divisor (B := out R X z) (C := out (flip R) X z)
      (D := out R X y) (E := out (flip R) X y)
      (o.sub xv) (f.sub xv) tx gx sx (by decide) (by decide) (.inl (by omega))
      (filter_subset _ _) (filter_subset _ _) (vertex_gap o f xv hz) (card_pos.mp b)
      (card_pos.mp x) big (filter_subset _ _) (filter_subset _ _)
      (vertex_gap o f xv (yv hy)) (by omega) (by omega)
  have cover : (out R X z).card+(out (flip R) X z).card ≤ (2*k+1)*(3*a+1) := by
    have := Nat.mul_le_mul_right (3*a+1) (show i ≤ 2*k+1 by omega)
    rw [Nat.sub_mul] at ic
    omega
  refine ⟨k,kl,ku,div,(Nat.mul_le_mul_left _ cover).trans_eq ?_⟩
  rw [sx,l.degree]
  ring

set_option maxHeartbeats 1200000 in
theorem second_nonexpanding (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2) (tz : Z.card = 3)
    (f : Free R (X ∪ Y ∪ Z)) (large : 63 ≤ X.card+Y.card)
    (special : Exceptional R X Y Z r 1) : ¬ Expands R Y s := by
  intro exp
  have ratio := double_ratio_bound xy rest o deg tx ty gx gy sx sy tz f
  have size : (X ∪ Y ∪ Z).card = X.card+Y.card+3 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,tz]
  have go : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have ex : contact R X Z (12*X.card) := by
    intro z hz b c
    have := quarter_profile o f xv tx gx (zs hz) (by omega) b c
    omega
  have ey : contact R Y Z (16*(2*s+2)) := by
    intro z hz b c
    have := incoming_expand yv o f exp (zs hz) b
    omega
  have budget := contact_sum xy rest o deg tx ty gx gy sx sy tz f large (by omega) le_rfl ex ey
  have bound : 4*(fromPart R X Z + fromPart R Y Z) ≤ 5*X.card+4*Y.card+8 := by omega
  obtain ⟨left,right⟩ := both_counts xy rest o deg tx ty gx gy sx sy tz f
  have none : (witnesses R Y X Z s 2).card = 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨xx,_,b,c⟩ := mem_filter.mp hx
    have := incoming_expand yv o f exp (xv xx) (by omega)
    omega
  obtain ⟨z,hz,avg⟩ := adjusted_average X Y zs o tz
  have hit := card_le_card (witness_subset (R := R) (X := X) (Y := Y) (r := r) (u := 1) tz hz)
  have small := extra_pair zs o tz z hz
  have total : r+s+2 ≤ (out R X z).card+(out R Y z).card+(out R Z z).card := by
    have g := go z (zs hz)
    unfold out at g ⊢
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter rest),
      filter_union,card_union_of_disjoint (disjoint_filter_filter xy)] at g
    exact g
  have flow : s*(out R X z).card ≤ (Y.card - (out (flip R) Y z).card)*(r+1) := by
    rw [union_comm X Y] at rest o f go
    rw [Nat.add_comm r s] at go
    exact two_traffic xy.symm rest o f go tx gy gx sx (by decide) tz hz
  have cut : (out R Y z).card+(out (flip R) Y z).card ≤ 2*s+2 := by
    by_cases q : 0 < (out R Y z).card
    · have := incoming_expand yv o f exp (zs hz) q
      omega
    have := pair_cap yv xv zs o f go (by rw [union_comm Y X]) tz gx hz (by omega)
    omega
  have ox := (cut_profile o f xv tx gx (zs hz)).1
  have div : 4 ∣ X.card := by obtain ⟨_,_,_,_,_,h⟩ := special; exact h
  have test := cut_divisor xv yv o f tx gx sx (by omega) special (zs hz) (by omega) (by omega)
  have m52 : X.card = 52 → (out R X z).card+(out (flip R) X z).card ≤ 36 := by
    intro eq
    by_contra! bad
    obtain ⟨k,kl,ku,dk,frac⟩ := test (by omega)
    rcases show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega with e|e|e|e <;>
      subst k <;> omega
  obtain ⟨big,wide,pos,high⟩ := expanding_exact sx sy large div (by omega) bound
    (by omega) (by omega) avg cut total (by omega) flow hit ox m52
  have dv : 16 ∣ X.card := by
    obtain ⟨k,kl,ku,dk,frac⟩ := test (by omega)
    rcases show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega with e|e|e|e <;>
      subst k <;> omega
  obtain ⟨J₀,J₁,J₂,J₃,a,h,w,_,rx,_,_,miss⟩ := four_cover
    (B := out R X z) (C := out (flip R) X z) (o.sub xv) (f.sub xv) tx gx sx
    (by omega) (filter_subset _ _) (filter_subset _ _) (vertex_gap o f xv (zs hz))
    (card_pos.mp pos) big wide
  exact (high dv).not_ge (w.witness_cap rx xy rest o f go ty gx gy sy tz hz miss)

end CH.Remainder

#print axioms CH.Remainder.second_nonexpanding
