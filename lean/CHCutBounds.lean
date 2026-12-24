import CHFourWitness
import CHWitnessEscape

/-!
# Bounds for two cuts through a lexicographic partition

The quotient boundary charges one full fiber for each unit of quotient
degree. At equality, a quotient of degree at most four forces each
side to have size divisible by the fiber order. In a four-cycle on
the second part, a sufficiently large witness set forces another
whole fiber to be avoided.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z B C : Finset α} {P : Finset (Finset α)}
    {r s u a k c j : ℕ} {z : α}

/-- A separated pair at the boundary limit has integral fiber sizes. -/
theorem fiber_cap (l : LexPartition R X P r u a k)
    (o : Oriented R X) (f : Free R X) (sx : X.card = 3*r+u)
    (lo : 1 ≤ u) (hi : u ≤ 2) (small : k ≤ 4)
    (bs : B ⊆ X) (cs : C ⊆ X) (gap : Gap R B C) (nb : B.Nonempty) (nc : C.Nonempty) :
    B.card+C.card ≤ 2*r+u+a ∧ (B.card+C.card = 2*r+u+a → 3*a+u ∣ B.card) := by
  have degree := l.degree
  constructor
  · obtain ⟨low,sub,_⟩ := l.lift_boundary bs cs gap nb nc rfl
    have := low.trans (card_le_card sub)
    have := gap_card bs cs gap
    omega
  intro eq
  have := l.inner_pos
  have := Nat.mul_le_mul_right (3*a+u) small
  obtain ⟨_,i,_,iu,ib,ic⟩ := l.integral_steps o f sx lo hi (.inr (by omega)) bs cs gap
    nb nc (by omega)
  have := Nat.mul_le_mul_right (3*a+u) (show i ≤ 2*k+1 by omega)
  rw [Nat.sub_mul] at ic
  rw [Nat.add_mul,Nat.mul_assoc,one_mul] at ic this
  refine ⟨i,?_⟩
  rw [Nat.mul_comm]
  omega

/-- More than one fiber of witnesses forces a predecessor fiber that
a common successor of the witness and the extra vertex must avoid. -/
theorem four_escape (l : LexPartition R Y P s 2 c j)
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (f : Free R (X ∪ Y ∪ Z))
    (d : ∀ v ∈ X ∪ Y ∪ Z, r+s+2 ≤ (out R (X ∪ Y ∪ Z) v).card)
    (gx : Reg R X r) (sx : X.card = 3*r+1) (sy : Y.card = 3*s+2)
    (tz : Z.card = 3) (hz : z ∈ Z) (single : s = 4*c+2) (two : 2 ≤ c)
    (many : r ≤ (out R X z).card) (pos : 0 < (out R Y z).card)
    (big : 11*Y.card < 16*((out R Y z).card+(out (flip R) Y z).card))
    (lots : 3*c+2 < (witnesses R X Y Z r 1).card) :
    s+(3*c+2)+(out (flip R) Y z).card ≤ Y.card := by
  have one : j = 1 := by
    have := l.degree
    exact Nat.eq_of_mul_eq_mul_right (show 0 < 3*c+2 by omega) (by omega)
  subst j
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : z ∈ X ∪ Y ∪ Z := mem_union_right _ hz
  obtain ⟨w,hw,J,hj,avoid,edges⟩ := l.predecessor_fiber (o.sub yv) (f.sub yv) sy two
    (filter_subset _ _) (filter_subset _ _) (vertex_gap o f yv zv) (card_pos.mp pos)
    big (witness_subset tz hz) lots
  obtain ⟨js,jc,_,_⟩ := l.part J hj
  rw [← jc]
  exact witness_escape xy rest o f d gx sx tz hz many hw js avoid edges

#print axioms fiber_cap
#print axioms four_escape
end CH.Remainder
