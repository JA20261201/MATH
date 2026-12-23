import CHSingleArithmetic
import CHSingleCount
import CHInCap

/-!
# A remainder of arbitrary size

Only the first part has to be vertex-transitive. The budget uses the
outdegrees inside the second part and the number of arcs inside the
third. There is no restriction on any individual cross arc.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {r s q : ℕ}

private theorem remainder_upper {V : Finset α} (o : Oriented R V) (f : Free R V)
    (d : MinThird R V) (sub : Z ⊆ V) :
    2 * (∑ z ∈ Z, (out (flip R) V z).card) + 3*Z.card ≤ Z.card*V.card := by
  have h := sum_le_sum (fun z hz => indegree_half o f d (sub (x := z) hz))
  simp only [two_mul, sum_add_distrib, sum_const_nat (fun _ _ => rfl)] at h
  rw [two_mul,Nat.mul_comm 3]
  exact h

/-- A test on the interiors alone. The middle part need not even be regular. -/
theorem triangle_remainder_budget
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (gx : Reg R X r) (third : ((X ∪ Y ∪ Z).card+2)/3 = q)
    (budget : 2*(∑ y ∈ Y, Remainder.allowance X.card r (out R Y y).card q Z.card)
      + Z.card*(X ∪ Y ∪ Z).card <
      2*(X.card*(q-r)+Y.card*q+(∑ z ∈ Z, (out (flip R) Z z).card))+3*Z.card) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have d : ∀ v ∈ X ∪ Y ∪ Z, q ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; omega
  have l := count_by_vertex (U := fun y =>
    Remainder.allowance X.card r (out R Y y).card q Z.card) xy rest o f d tx gx
      (fun _ _ => Remainder.cap)
  have h := remainder_upper o f deg (subset_union_right : Z ⊆ X ∪ Y ∪ Z)
  omega

private theorem gap_arithmetic {m n t : ℕ} (hr : 3*r < m)
    (total : m+n+t ≤ 3*q) (order : m+3*t ≤ 2*n)
    (slack : 3*s+2*(m-3*r)+4*t ≤ n) :
    2*(n*Remainder.allowance m r s q t)+t*(m+n+t) ≤ 2*(m*(q-r)+n*q) := by
  have cap : 6*Remainder.allowance m r s q t + 5*t ≤ 2*m+6*q := by
    unfold Remainder.allowance
    omega
  have lo : 2*n+2*t ≤ 6*(q-r) := by omega
  linarith only [Nat.mul_le_mul_left n cap, Nat.mul_le_mul_left m lo,
    Nat.mul_le_mul_left t order]

/-- If the order minus three times the degree bound on Y is large enough,
there is no size bound on Z. Its entire induced relation may be arbitrary. -/
theorem triangle_arbitrary_third
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (nz : Z.Nonempty)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (gx : Reg R X r) (gy : ∀ y ∈ Y, (out R Y y).card ≤ s)
    (order : X.card+3*Z.card ≤ 2*Y.card)
    (slack : 3*s+2*(X.card-3*r)+4*Z.card ≤ Y.card) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have xs : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have hr := vt_bound nx (o.sub xs) (f.sub xs) tx gx
  let k := ((X ∪ Y ∪ Z).card+2)/3
  have d : ∀ v ∈ X ∪ Y ∪ Z, k ≤ (out R (X ∪ Y ∪ Z) v).card :=
    fun v hv => by have := deg v hv; unfold k; omega
  have l := single_count xy rest o f d tx gx gy Remainder.cap
  have h := remainder_upper o f deg (subset_union_right : Z ⊆ X ∪ Y ∪ Z)
  have tot : (X ∪ Y ∪ Z).card = X.card+Y.card+Z.card := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy]
  have e : X.card+Y.card+Z.card ≤ 3*k := by unfold k; omega
  have b := gap_arithmetic hr e order slack
  rw [tot] at h
  have := card_pos.mpr nz
  omega

end CH
#print axioms CH.triangle_remainder_budget
#print axioms CH.triangle_arbitrary_third
