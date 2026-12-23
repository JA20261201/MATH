import CHSingleCount
import CHInCap

/-!
# Three extra vertices with no comparison of the large orders

Use the two units of slack in the separation bound. When both
transitive orders exceed three times their respective internal degrees
by at least two, the two counts together contradict the strict indegree
bound. No expansion or density condition is required.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH
namespace Remainder

def sharp_allowance (m r s q t : ℕ) : ℕ :=
  max ((4*m+3*s-6*r-2)/3) (max (m+2*s+t-q) ((m+s+q)/2))

theorem sharp_cap {m r s q t : ℕ} (b c e : ℕ) (he : e ≤ t) (d : q ≤ s+b+e)
    (cut : 3*(b+c)+6*r+1 < 4*m ∨ 2*b+c ≤ m ∨ b+2*c ≤ m) :
    c+q ≤ sharp_allowance m r s q t + e := by
  unfold sharp_allowance
  omega

variable {m n r s q t A B U W : ℕ}

set_option maxHeartbeats 3500000 in
private theorem sharp_linear (hr : 3*r+2 ≤ m) (hs : 3*s+2 ≤ n)
    (deg : m+n+t = 3*q) (size : t = 3)
    (ea : A+2*n+3*t = 6*(q-r)) (eb : B+2*m+3*t = 6*(q-s))
    (u : U = sharp_allowance m r s q t) (w : W = sharp_allowance n s r q t)
    (high : A+2*m+6*q < 6*U+3*t) (pos : 2*n+6*q < 6*W+3*t) :
    6*U+6*W+6*t ≤ 2*m+2*n+12*q+A+B ∧ 6*W+3*t ≤ 2*n+6*q+A := by
  unfold sharp_allowance at u w
  omega

/-- With m ≥ n, at least one of the two counts forces the sum of the
indegrees of the remainder to reach t times (m+n)/2. -/
theorem sharp_compare (ord : n ≤ m) (hr : 3*r+2 ≤ m) (hs : 3*s+2 ≤ n)
    (deg : m+n+t = 3*q) (size : t = 3) :
    2*(n*sharp_allowance m r s q t)+t*(m+n) ≤ 2*(m*(q-r)+n*q) ∨
    2*(m*sharp_allowance n s r q t)+t*(m+n) ≤ 2*(n*(q-s)+m*q) := by
  let A := 6*(q-r)-2*n-3*t
  let B := 6*(q-s)-2*m-3*t
  have ea : A+2*n+3*t = 6*(q-r) := by unfold A; omega
  have eb : B+2*m+3*t = 6*(q-s) := by unfold B; omega
  have ma := congrArg (m * ·) ea
  have nb := congrArg (n * ·) eb
  by_contra! bad
  have high : A+2*m+6*q < 6*sharp_allowance m r s q t+3*t := by
    by_contra! small
    linarith only [ma,bad.1,Nat.mul_le_mul_left n small,Nat.mul_le_mul_right A ord]
  have pos : 2*n+6*q < 6*sharp_allowance n s r q t+3*t := by
    by_contra! small
    linarith only [nb,bad.2,Nat.mul_le_mul_left m small,Nat.zero_le (n*B)]
  obtain ⟨both,right⟩ := sharp_linear hr hs deg size ea eb rfl rfl high pos
  have eq := Nat.sub_add_cancel ord
  linarith only [ma,nb,bad.1,bad.2,Nat.mul_le_mul_left n both,
    Nat.mul_le_mul_left (m-n) right,congrArg (· * (6*sharp_allowance n s r q t+3*t)) eq,
    congrArg (· * (2*n+6*q+A)) eq]

end Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s q : ℕ}

private theorem sharp_count_strict
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (deg : MinThird R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card)
    (tx : VT R X) (gx : Reg R X r) (gy : Reg R Y s)
    (tz : Z.card = 3) (size : 3 < (X ∪ Y ∪ Z).card) :
    2*(X.card*(q-r)+Y.card*q) <
      2*(Y.card*Remainder.sharp_allowance X.card r s q Z.card)+Z.card*(X.card+Y.card) := by
  have lo := count_by_vertex_sharp (U := fun _ => Remainder.sharp_allowance X.card r s q Z.card)
    xy rest o f d tx gx (fun y hy => by rw [(gy y hy).1]; exact Remainder.sharp_cap)
  rw [sum_const_nat (fun _ _ => rfl)] at lo
  have tot : (X ∪ Y ∪ Z).card = X.card+Y.card+Z.card := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy]
  have upper (z : α) (hz : z ∈ Z) :
      2 * (out (flip R) (X ∪ Y ∪ Z) z).card < X.card+Y.card := by
    have hv := mem_union_right (X ∪ Y) hz
    have := indegree_strict o f deg size hv
    omega
  have high := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < Z.card by omega)) upper
  simp only [two_mul, sum_add_distrib, sum_const_nat (fun _ _ => rfl)] at high
  omega

/-- Three extra vertices in the case of total order divisible by three.
The two transitive orders and degrees need not match. -/
theorem triangle_sharp_third (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (size : X.card+Y.card+3 = 3*q) (tz : Z.card = 3)
    (gx : Reg R X r) (gy : Reg R Y s)
    (sx : 3*r+2 ≤ X.card) (sy : 3*s+2 ≤ Y.card)
    (tx : VT R X) (ty : VT R Y) : ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have total : (X ∪ Y ∪ Z).card = X.card+Y.card+Z.card := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy]
  have d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have strict : 3 < (X ∪ Y ∪ Z).card := by omega
  have e : X.card+Y.card+Z.card = 3*q := by omega
  have a := sharp_count_strict xy rest o f deg d tx gx gy tz strict
  rw [union_comm X Y] at rest o f deg d strict
  have b := sharp_count_strict xy.symm rest o f deg d ty gy gx tz strict
  rw [Nat.add_comm Y.card X.card] at b
  rcases le_total Y.card X.card with ord|ord
  · rcases Remainder.sharp_compare ord sx sy e tz with p|p
    · exact a.not_ge p
    · exact b.not_ge p
  rw [Nat.add_comm X.card Y.card] at e a b
  rcases Remainder.sharp_compare ord sy sx e tz with p|p
  · exact b.not_ge p
  · exact a.not_ge p

end CH
#print axioms CH.Remainder.sharp_cap
#print axioms CH.Remainder.sharp_compare
#print axioms CH.triangle_sharp_third
