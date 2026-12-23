import CHMissing
import CHMissingOut
import CHDenseMatch

/-!
# Three equal expanding parts, with no restriction on their common degree

A violation of the incoming bound leaves two sets A, B across which
all arcs must go from B to A. A matching between them charges at least
m-2r per matched edge against two sums bounded by r² each.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z V : Finset α}
    {m r : ℕ}

private theorem dense_side {P T : Finset α} {v : α}
    (o : Oriented R V) (hv : v ∈ V) (ps : P ⊆ V) (sub : T ⊆ P)
    (size : P.card = m) (degree : m-r ≤ (out R P v).card + (out (flip R) P v).card)
    (miss : ∀ w ∈ T, ¬ R w v) :
    T.card ≤ (out R T v).card + r := by
  let N := out R P v ∪ out (flip R) P v
  have di : Disjoint (out R P v) (out (flip R) P v) := by
    refine disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨wp,vw⟩ := mem_filter.mp hw
    exact o v hv w (ps wp) vw (mem_filter.mp hw').2
  have cap : (T ∪ N).card ≤ P.card :=
    card_le_card (union_subset sub (union_subset (filter_subset _ _) (filter_subset _ _)))
  have large : m-r ≤ N.card := by unfold N; rwa [card_union_of_disjoint di]
  have hit : T ∩ N ⊆ out R T v := by
    intro w hw
    obtain ⟨wt,wn⟩ := mem_inter.mp hw
    rcases mem_union.mp wn with a | b
    · exact mem_filter.mpr ⟨wt,(mem_filter.mp a).2⟩
    exact (miss w wt (mem_filter.mp b).2).elim
  have := card_le_card hit
  have := card_union_add_card_inter T N
  omega

namespace Triple
variable (h : Triple R X Y Z V m r)
include h

theorem all_safe : Safe R X Y (m-r) := by
  by_contra bad
  obtain ⟨v,hv,_,big,a,_⟩ := h.witness bad
  have yz := h.no_chain bad
  have zy := h.no_shared bad
  have yx := h.reverse_safe bad
  have hr := h.large
  let A := out R Z v
  let B := out (flip R) Y v
  have az : A ⊆ Z := filter_subset _ _
  have bys : B ⊆ Y := filter_subset _ _
  have gap (z : α) (hz : z ∈ A) (y : α) (hy : y ∈ B) : ¬ R z y := by
    intro e
    exact h.f v (h.sub hv) z (h.rot.rot.sub (az hz)) y (h.rot.sub (bys hy))
      (mem_filter.mp hz).2 e (mem_filter.mp hy).2
  have rowB (y : α) (hy : y ∈ B) : A.card ≤ (out R A y).card + r :=
    dense_side h.o (h.rot.sub (bys hy)) h.rot.rot.sub az h.sz
      (h.cross_degree yz (bys hy)) (fun z hz => gap z hz y hy)
  have colA (z : α) (hz : z ∈ A) : B.card ≤ (out (flip R) B z).card + r := by
    apply dense_side h.o.rev (h.rot.rot.sub (az hz)) h.rot.sub bys h.sy
    · rw [add_comm]
      exact h.rot.rot.swap.cross_degree zy (az hz)
    exact gap z hz
  let u := fun y => (out (flip R) Z y).card
  let w := fun z => (out R Y z).card
  have cost : ∀ y ∈ B, ∀ z ∈ A, R y z → r+1 ≤ u y + w z := by
    intro y hy z hz e
    have cap := avoid_arc h.sub h.sx h.f (h.rot.sub (bys hy)) (h.rot.rot.sub (az hz)) e
    have := h.swap.match_degree yx (bys hy)
    have := h.rot.match_degree yz (bys hy)
    have := h.rot.row (bys hy)
    have := h.rot.rot.row (az hz)
    unfold u w
    omega
  have na : 2*r < A.card := by unfold A; omega
  have nb : 2*r < B.card := by unfold B; omega
  have lower := dense_sum na nb rowB colA u w cost
  have upper := Nat.add_le_add (h.loss_in zy hv a) (h.loss_out yz hv big)
  change (∑ y ∈ B, u y) + (∑ z ∈ A, w z) ≤ r*r + r*r at upper
  have total := lower.trans upper
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.two_mul] at total
  omega

theorem in_cap_all {x : α} (hx : x ∈ X) :
    (out (flip R) V x).card ≤ m := by
  have u : out (flip R) V x =
      out (flip R) X x ∪ out (flip R) Y x ∪ out (flip R) Z x := by
    unfold out
    rw [← h.cover, filter_union, filter_union]
  rw [u]
  have c := card_union_le (out (flip R) X x ∪ out (flip R) Y x) (out (flip R) Z x)
  have b := card_union_le (out (flip R) X x) (out (flip R) Y x)
  have := (h.rx x hx).2
  have := h.match_degree h.all_safe hx
  have k := h.rot.rot.swap
  have := k.match_degree k.all_safe hx
  have := h.row hx
  have := h.large
  omega

theorem impossible_all : False := by
  have pos := h.large
  have total := h.total
  refine triangle_capped (card_pos.mp (by omega)) h.o h.d ?_ h.f
  intro v hv
  have cap : (out (flip R) V v).card ≤ m := by
    rw [← h.cover,mem_union,mem_union] at hv
    rcases hv with (x|y)|z
    · exact h.in_cap_all x
    · exact h.rot.in_cap_all y
    · exact h.rot.rot.in_cap_all z
  omega

end Triple

/-- The cross edges are completely arbitrary. The expansion hypothesis
refers only to sets and edges inside each of the three parts. -/
theorem triangle_three_expanding_all
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (sx : X.card = m) (sy : Y.card = m) (sz : Z.card = m) (pos : 0 < m)
    (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z))
    (rx : Reg R X r) (ry : Reg R Y r) (rz : Reg R Z r)
    (ex : Expands R X r) (ey : Expands R Y r) (ez : Expands R Z r) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  have total : (X ∪ Y ∪ Z).card = 3*m := by
    rw [card_union_of_disjoint rest, card_union_of_disjoint xy, sx, sy, sz]
    omega
  intro f
  have hr : 3*r < m := by
    by_contra! no
    have sub : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
    apply triangle_semidegree (card_pos.mp (sx.symm ▸ pos)) (o.sub sub) _ _ (f.sub sub)
    · intro x hx
      rw [(rx x hx).1,sx]
      exact no
    · intro x hx
      rw [(rx x hx).2,sx]
      exact no
  have h : Triple R X Y Z (X ∪ Y ∪ Z) m r :=
    ⟨rfl,total,sx,sy,sz,hr,o,d,f,rx,ry,rz,ex,ey,ez⟩
  exact h.impossible_all

/-- Three transitive parts of the same prime order and internal degree. -/
theorem triangle_three_prime_all
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (sx : X.card = m) (sy : Y.card = m) (sz : Z.card = m) (pr : Nat.Prime m)
    (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z))
    (rx : Reg R X r) (ry : Reg R Y r) (rz : Reg R Z r)
    (tx : VT R X) (ty : VT R Y) (tz : VT R Z) :
    ¬ Free R (X ∪ Y ∪ Z) :=
  triangle_three_expanding_all xy rest sx sy sz pr.pos o d rx ry rz
    (expands_prime (by rwa [sx]) (o.sub (subset_union_left.trans subset_union_left)) tx rx)
    (expands_prime (by rwa [sy]) (o.sub (subset_union_right.trans subset_union_left)) ty ry)
    (expands_prime (by rwa [sz]) (o.sub subset_union_right) tz rz)

end CH

#print axioms CH.Triple.all_safe
#print axioms CH.triangle_three_expanding_all
#print axioms CH.triangle_three_prime_all
