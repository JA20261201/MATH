import CHCut

/-!
# Triangle criteria with a vertex-transitive induced subgraph

All degrees count vertices of a specified finite set. The automorphisms witnessing
transitivity of a part do not have to preserve edges between different parts.
The degree criteria use only the outdegrees on the complement, either
individually or via upper bounds on the classes of an arbitrary finite partition.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y : Finset α} {r : ℕ}

/-- Every vertex has at least one third of the order of the graph as outdegree. -/
def MinThird (R : α → α → Prop) (V : Finset α) : Prop :=
  ∀ v ∈ V, V.card ≤ 3 * (out R V v).card

/-- The ceiling of a third of the graph order when the parts have sizes m and s. -/
def threshold (m s : ℕ) : ℕ := (m + s + 2) / 3

private lemma part_degree (disj : Disjoint X Y) (d : MinThird R (X ∪ Y))
    {v : α} (hv : v ∈ X ∪ Y) :
    X.card + Y.card ≤ 3 * ((out R X v).card + (out R Y v).card) := by
  have h := d v hv
  rw [card_union_of_disjoint disj] at h
  unfold out at h
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter disj)] at h
  exact h

/-- Counting the edges directed from the regular part to its complement. -/
private lemma cross_total (disj : Disjoint X Y) (g : Reg R X r)
    (d : MinThird R (X ∪ Y)) :
    X.card * (threshold X.card Y.card - r) ≤
      ∑ y ∈ Y, (out (flip R) X y).card := by
  calc
    _ = ∑ _ ∈ X, (threshold X.card Y.card - r) :=
      (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ x ∈ X, (out R Y x).card := by
      refine sum_le_sum fun x hx => ?_
      have h := part_degree disj d (mem_union_left Y hx)
      rw [(g x hx).1] at h
      unfold threshold
      omega
    _ = _ := double_count X Y R

/-- With no directed triangle, no edge can run from an out-neighbor
of y to an in-neighbor of y. -/
private lemma neighborhood_gap (o : Oriented R (X ∪ Y)) (f : Free R (X ∪ Y))
    {y : α} (hy : y ∈ Y) : Gap R (out R X y) (out (flip R) X y) := by
  have hv := mem_union_right X hy
  constructor
  · apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h, e⟩ := mem_filter.mp hz
    exact o y hv z (mem_union_left Y h) e (mem_filter.mp hz').2
  · intro u hu v hv' e
    obtain ⟨huX, eu⟩ := mem_filter.mp hu
    obtain ⟨hvX, ev⟩ := mem_filter.mp hv'
    exact f y hv u (mem_union_left Y huX) v (mem_union_left Y hvX) eu e ev

/-- Here c is the maximum number of edges from X into a single y in Y.
The inequality m² + s² ≥ 2ms absorbs the unequal part sizes. -/
private lemma cross_arith {m s r a b c : ℕ}
    (hm : 0 < m) (hs : 0 < s) (hr : 3 * r < m)
    (havg : m * (m + s) ≤ 3 * (m * r + s * c))
    (hd : m + s ≤ 3 * (a + b)) (ha : m * a ≤ s * r) :
    m < 3 * b ∧ m < 3 * c ∧ 4 * m ≤ 3 * (b + c) + 6 * r := by
  have hb : m * m + s * m ≤ 3 * (s * r + m * b) := by
    linarith only [Nat.mul_le_mul_left m hd, ha]
  have hb' : m < 3 * b := by
    by_contra! h
    linarith only [Nat.mul_le_mul_left m h, hb, Nat.mul_lt_mul_of_pos_left hr hs]
  have hc' : m < 3 * c := by
    by_contra! h
    linarith only [Nat.mul_le_mul_left s h, havg, Nat.mul_lt_mul_of_pos_left hr hm]
  refine ⟨hb', hc', Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos hm hs)⟩
  have hsquare : 2 * m * s ≤ m * m + s * s := by
    apply Int.ofNat_le.mp
    push_cast
    linarith only [sq_nonneg ((m : ℤ) - s)]
  linarith only [Nat.mul_le_mul_left s hb, Nat.mul_le_mul_left m havg,
    Nat.mul_le_mul_left (m - 3 * r) hsquare,
    Nat.mul_le_mul_right (m * m + s * s) (Nat.sub_add_cancel hr.le).le,
    Nat.mul_le_mul_right (2 * m * s) (Nat.sub_add_cancel hr.le).ge]

/-- Theorem B. A vertex-transitive part suffices when the normalized
maximum outdegree on the complement is no larger. -/
theorem triangle_of_degree_cap (hx : X.Nonempty) (hy : Y.Nonempty)
    (disj : Disjoint X Y) (o : Oriented R (X ∪ Y)) (d : MinThird R (X ∪ Y))
    (t : VT R X) (g : Reg R X r)
    (cap : ∀ y ∈ Y, X.card * (out R Y y).card ≤ Y.card * r) :
    ¬ Free R (X ∪ Y) := by
  intro f
  have ox : Oriented R X := o.sub subset_union_left
  have fx : Free R X := f.sub subset_union_left
  have hr := vt_bound hx ox fx t g
  obtain ⟨y, hy', hmax⟩ := Y.exists_max_image (fun z => (out (flip R) X z).card) hy
  have bound := (cross_total disj g d).trans (sum_le_sum hmax)
  rw [sum_const_nat (fun _ _ => rfl)] at bound
  have avg : X.card * (X.card + Y.card) ≤
      3 * (X.card * r + Y.card * (out (flip R) X y).card) := by
    have h : X.card + Y.card ≤ 3 * (r + (threshold X.card Y.card - r)) := by
      unfold threshold
      omega
    linarith only [Nat.mul_le_mul_left X.card h, bound]
  have hd := part_degree disj d (mem_union_right X hy')
  rw [Nat.add_comm (out R X y).card] at hd
  obtain ⟨hb, hc, hsum⟩ := cross_arith (card_pos.mpr hx) (card_pos.mpr hy) hr avg hd (cap y hy')
  exact (Nat.not_lt_of_ge hsum) (cut ox fx t g (filter_subset _ _) (filter_subset _ _)
    (neighborhood_gap o f hy') (by omega) (by omega))

/-- Theorem A. Each part separately is vertex-transitive.
No condition on the edges between the two parts is imposed. -/
theorem triangle_two_parts (hx : X.Nonempty) (hy : Y.Nonempty)
    (disj : Disjoint X Y) (o : Oriented R (X ∪ Y)) (d : MinThird R (X ∪ Y))
    (tx : VT R X) (ty : VT R Y) : ¬ Free R (X ∪ Y) := by
  obtain ⟨a, ga⟩ := tx.reg
  obtain ⟨b, gb⟩ := ty.reg
  rcases le_total (X.card * b) (Y.card * a) with h | h
  · apply triangle_of_degree_cap hx hy disj o d tx ga
    intro y hy'
    rw [(gb y hy').1]
    exact h
  · rw [union_comm] at o d ⊢
    apply triangle_of_degree_cap hy hx disj.symm o d ty gb
    intro x hx'
    rw [(ga x hx').1]
    exact h

/-- For a fixed lower bound b on edges from y to X, this is the maximum
number of incoming edges from X permitted by disjointness and the cut bound.
Natural subtraction truncates at zero. The subtraction of one in the first
branch records that the cut bound is strict. -/
def incomingLimit (m r b : ℕ) : ℕ :=
  min (m - b)
    (max ((4 * m - 6 * r - 1) / 3 - b) (max (m - 2 * b) ((m - b) / 2)))

/-- A stronger lower bound on edges from y to X reduces the allowance. -/
theorem incomingLimit_antitone {m b b' : ℕ} (h : b ≤ b') :
    incomingLimit m r b' ≤ incomingLimit m r b := by
  unfold incomingLimit
  exact min_le_min (Nat.sub_le_sub_left h _)
    (max_le_max (Nat.sub_le_sub_left h _)
      (max_le_max (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ h) _)
        (Nat.div_le_div_right (Nat.sub_le_sub_left h _))))

private lemma incoming_of_gap {B C : Finset α}
    (ox : Oriented R X) (fx : Free R X) (t : VT R X) (g : Reg R X r)
    (s : B ⊆ X) (u : C ⊆ X) (gap : Gap R B C) :
    C.card ≤ incomingLimit X.card r B.card := by
  have cap := card_le_card (union_subset s u)
  rw [card_union_of_disjoint gap.1] at cap
  unfold incomingLimit
  refine Nat.le_min.mpr ⟨by omega, ?_⟩
  by_cases hb : X.card < 2 * B.card + C.card
  · by_cases hc : X.card < B.card + 2 * C.card
    · have sum := cut ox fx t g s u gap hb hc
      exact le_max_of_le_left (by omega)
    · exact le_max_of_le_right (le_max_of_le_right (by omega))
  · exact le_max_of_le_right (le_max_of_le_left (by omega))

/-- A necessary condition for the absence of a directed triangle.
Only the outdegree sequence of Y and the parameters of X occur in the bound. -/
theorem degree_sequence_bound (disj : Disjoint X Y) (o : Oriented R (X ∪ Y))
    (d : MinThird R (X ∪ Y)) (t : VT R X) (g : Reg R X r) (f : Free R (X ∪ Y)) :
    X.card * (threshold X.card Y.card - r) ≤
      ∑ y ∈ Y, incomingLimit X.card r (threshold X.card Y.card - (out R Y y).card) := by
  apply (cross_total disj g d).trans
  refine sum_le_sum fun y hy => ?_
  have ox : Oriented R X := o.sub subset_union_left
  have fx : Free R X := f.sub subset_union_left
  have lower : threshold X.card Y.card - (out R Y y).card ≤ (out R X y).card := by
    have hy' := part_degree disj d (mem_union_right X hy)
    unfold threshold
    omega
  exact (incoming_of_gap ox fx t g (filter_subset _ _) (filter_subset _ _)
    (neighborhood_gap o f hy)).trans (incomingLimit_antitone lower)

/-- Strict failure of the degree-sequence bound forces a directed triangle. -/
theorem triangle_of_degree_sequence (disj : Disjoint X Y) (o : Oriented R (X ∪ Y))
    (d : MinThird R (X ∪ Y)) (t : VT R X) (g : Reg R X r)
    (small : (∑ y ∈ Y, incomingLimit X.card r (threshold X.card Y.card - (out R Y y).card)) <
      X.card * (threshold X.card Y.card - r)) : ¬ Free R (X ∪ Y) :=
  fun f => (not_lt_of_ge (degree_sequence_bound disj o d t g f)) small

/-- Partition Y into arbitrarily many classes and bound the degrees
inside all of Y separately on each class. The classes need no symmetry. -/
theorem triangle_of_partition {ι : Type*} {I : Finset ι} {P : ι → Finset α} {a : ι → ℕ}
    (disj : Disjoint X Y) (o : Oriented R (X ∪ Y)) (d : MinThird R (X ∪ Y))
    (t : VT R X) (g : Reg R X r) (cover : I.biUnion P = Y)
    (pairwise : (I : Set ι).PairwiseDisjoint P)
    (upper : ∀ i ∈ I, ∀ y ∈ P i, (out R Y y).card ≤ a i)
    (small : (∑ i ∈ I, (P i).card * incomingLimit X.card r (threshold X.card Y.card - a i)) <
      X.card * (threshold X.card Y.card - r)) : ¬ Free R (X ∪ Y) := by
  apply triangle_of_degree_sequence disj o d t g
  let L := fun y => incomingLimit X.card r (threshold X.card Y.card - (out R Y y).card)
  change (∑ y ∈ Y, L y) < _
  apply lt_of_le_of_lt _ small
  calc
    _ = ∑ y ∈ I.biUnion P, L y := congrArg (fun Z : Finset α => ∑ y ∈ Z, L y) cover.symm
    _ = ∑ i ∈ I, ∑ y ∈ P i, L y := sum_biUnion pairwise
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      calc
        _ ≤ ∑ _ ∈ P i, incomingLimit X.card r (threshold X.card Y.card - a i) :=
          sum_le_sum fun y hy =>
            incomingLimit_antitone (Nat.sub_le_sub_left (upper i hi y hy) _)
        _ = _ := sum_const_nat (fun _ _ => rfl)

/-- One unit for each of the first u outgoing edges above r at a
vertex of Y, and two for each subsequent edge. -/
def excessCost (r u a : ℕ) : ℕ :=
  max (a - r) (2 * (a - r) - u)

/-- The number of excess edges per vertex that incur unit cost. -/
def excessThreshold (m r : ℕ) : ℕ := m - 3 * r - (if m % 3 = 0 then 1 else 0)

/-- The slack in the rounded strict cut bound per vertex of the complement. -/
def excessBudget (m : ℕ) : ℕ := if m % 3 = 2 then 2 else 1

private lemma equal_arith {m r a : ℕ} (hr : 3 * r < m) :
    incomingLimit m r (threshold m m - a) + excessBudget m ≤
      (threshold m m - r) + excessCost r (excessThreshold m r) a := by
  let T := threshold m m
  let e := excessBudget m
  let k := excessThreshold m r
  let q := (4 * m - 6 * r - 1) / 3
  -- The four inequalities control zero truncation and the three terms of the maximum.
  have h : r + e ≤ T ∧ q + e + 2 * r ≤ 2 * T ∧
      m + 3 * r + e + k ≤ 3 * T ∧ m + 3 * r + 2 * e ≤ 3 * T := by
    unfold T e k q threshold excessBudget excessThreshold
    split <;> split <;> omega
  have bound (t p j w : ℕ) (h' : r + p ≤ t ∧ w + p + 2 * r ≤ 2 * t ∧
      m + 3 * r + p + j ≤ 3 * t ∧ m + 3 * r + 2 * p ≤ 3 * t) :
      min (m - (t - a)) (max (w - (t - a))
        (max (m - 2 * (t - a)) ((m - (t - a)) / 2))) + p ≤ t - r + excessCost r j a := by
    apply le_trans (Nat.add_le_add_right (min_le_right _ _) _)
    unfold excessCost
    omega
  exact bound T e k q h

/-- An equal-size criterion for arbitrary m > 3r. It also applies when
the total number of vertices is divisible by three. -/
theorem triangle_of_total_excess (hr : 3 * r < X.card) (hy : Y.card = X.card)
    (disj : Disjoint X Y) (o : Oriented R (X ∪ Y)) (d : MinThird R (X ∪ Y))
    (t : VT R X) (g : Reg R X r)
    (small : (∑ y ∈ Y, excessCost r (excessThreshold X.card r) (out R Y y).card) <
      X.card * excessBudget X.card) : ¬ Free R (X ∪ Y) := by
  apply triangle_of_degree_sequence disj o d t g
  have h := sum_le_sum (s := Y) (fun y _ => equal_arith (a := (out R Y y).card) hr)
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl), hy] at h
  rw [hy]
  omega

/-- When m = 3r+u with u=1 or u=2, both parameters simplify to u. -/
theorem triangle_of_excess {u : ℕ} (hu : u = 1 ∨ u = 2)
    (hx : X.card = 3 * r + u) (hy : Y.card = X.card)
    (disj : Disjoint X Y) (o : Oriented R (X ∪ Y)) (d : MinThird R (X ∪ Y))
    (t : VT R X) (g : Reg R X r)
    (small : (∑ y ∈ Y, excessCost r u (out R Y y).card) < X.card * u) :
    ¬ Free R (X ∪ Y) := by
  apply triangle_of_total_excess (by omega) hy disj o d t g
  have h₁ : excessThreshold X.card r = u := by unfold excessThreshold; split <;> omega
  have h₂ : excessBudget X.card = u := by unfold excessBudget; split <;> omega
  rw [h₁, h₂]
  exact small

/-- For order 3r+1 on each side, up to r vertices may have
internal outdegree r+2 on the side without transitivity. -/
theorem triangle_with_exceptions {E : Finset α}
    (hx : X.card = 3 * r + 1) (hy : Y.card = X.card)
    (disj : Disjoint X Y) (o : Oriented R (X ∪ Y)) (d : MinThird R (X ∪ Y))
    (t : VT R X) (g : Reg R X r) (sub : E ⊆ Y) (count : E.card ≤ r)
    (normal : ∀ y ∈ Y, y ∉ E → (out R Y y).card ≤ r)
    (exceptional : ∀ y ∈ E, (out R Y y).card ≤ r + 2) :
    ¬ Free R (X ∪ Y) := by
  apply triangle_of_excess (Or.inl rfl) hx hy disj o d t g
  have charges : ∀ y ∈ Y, excessCost r 1 (out R Y y).card ≤ if y ∈ E then 3 else 0 := by
    intro y hy'
    unfold excessCost
    by_cases h : y ∈ E
    · rw [ite_eq_left h]
      have := exceptional y h
      omega
    · rw [ite_eq_right h]
      have := normal y hy' h
      omega
  have hfilter : Y.filter (· ∈ E) = E := by
    ext y
    exact mem_filter.trans ⟨fun z => z.2, fun z => ⟨sub z, z⟩⟩
  apply lt_of_le_of_lt (sum_le_sum charges)
  rw [← sum_filter, hfilter, sum_const_nat (fun _ _ => rfl), hx]
  omega

end CH

#print axioms CH.triangle_two_parts
#print axioms CH.triangle_of_degree_cap
#print axioms CH.degree_sequence_bound
#print axioms CH.triangle_of_degree_sequence
#print axioms CH.triangle_of_partition
#print axioms CH.triangle_of_total_excess
#print axioms CH.triangle_of_excess
#print axioms CH.triangle_with_exceptions
