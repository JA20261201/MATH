import Std

/- Two filtered ranks and simultaneous exchange, using zero-based slots.
   The vector-space facts about spans and the module exact sequence
   enter as hypotheses. Arrays are read on a finite initial segment.
   The second independence test uses the slot-dependent socle maps. -/
namespace Flags

variable {Y : Type} [Add Y]

/-- Cancellation by members of an additive subspace. -/
def Cancel (S : Y → Prop) : Prop :=
  ∀ x y, S (x+y) → (S x → S y) ∧ (S y → S x)

theorem simultaneous {D P Q : Y → Prop}
    (add : ∀ x y, D x → D y → D (x+y))
    (p : Cancel P) (q : Cancel Q)
    {x y : Y} (dx : D x) (dy : D y) (px : ¬ P x) (qy : ¬ Q y) :
    ∃ z, D z ∧ ¬ P z ∧ ¬ Q z := by
  by_cases qx : Q x
  · by_cases py : P y
    · exact ⟨x+y, add x y dx dy, fun h => px ((p x y h).2 py),
        fun h => qy ((q x y h).1 qx)⟩
    · exact ⟨y, dy, py, qy⟩
  · exact ⟨x, dx, px, qx⟩

def change (x : Nat → Y) (j : Nat) (v : Y) (i : Nat) := if i = j then v else x i

/-- l is the list of chosen lengths. No linear structure is imposed on the
    arrays themselves. top x j refers to independence of the first j images;
    soc x j to independence of the socle images in slots j through n-1.
    The two cancellation laws are only needed when the other relevant
    columns are independent; failure after replacement is then the preimage
    of their span. The fresh choices use the respective rank inequalities. -/
structure Frame (Y : Type) [Add Y] (a b l : Nat → Nat) (n : Nat) where
  pool : Nat → Y → Prop
  add : ∀ j x y, pool j x → pool j y → pool j (x+y)
  top : (Nat → Y) → Nat → Prop
  soc : (Nat → Y) → Nat → Prop
  emptyTop : ∀ x, top x 0
  emptySoc : ∀ x, soc x n
  append : ∀ j x, j < n → top x j → j < a (l j) →
    ∃ v, pool j v ∧ top (change x j v) (j+1)
  first : ∀ j x, j < n → top x n → Cancel (fun v => ¬ top (change x j v) n)
  second : ∀ j x, j < n → soc x (j+1) → Cancel (fun v => ¬ soc (change x j v) j)
  prepend : ∀ j x, j < n → soc x (j+1) → n-(j+1) < b (l j) →
    ∃ v, pool j v ∧ soc (change x j v) j

variable {a b l : Nat → Nat} {n : Nat} (F : Frame Y a b l n)

def valid (x : Nat → Y) (k : Nat) := ∀ i, i < k → F.pool i (x i)

theorem replace {x : Nat → Y} {j k : Nat} {v : Y}
    (hx : valid F x k) (hv : F.pool j v) : valid F (change x j v) k := by
  intro i hi
  by_cases h : i = j
  · subst i; simpa [change] using hv
  · simpa [change, h] using hx i hi

theorem ascend [Zero Y] (low : ∀ j, j < n → j < a (l j))
    (k : Nat) (hk : k ≤ n) :
    ∃ x, valid F x k ∧ F.top x k := by
  induction k with
  | zero => exact ⟨fun _ => 0, fun i hi => by omega, F.emptyTop _⟩
  | succ j ih =>
    obtain ⟨x, hx, ht⟩ := ih (by omega)
    obtain ⟨v, hv, hp⟩ := F.append j x hk ht (low j hk)
    refine ⟨change x j v, ?_, hp⟩
    intro i hi
    by_cases h : i = j
    · subst i; simpa [change] using hv
    · simpa [change, h] using hx i (by omega)

theorem exchange {x : Nat → Y} {j : Nat} (hj : j < n)
    (hx : valid F x n) (ht : F.top x n) (hs : F.soc x (j+1))
    (capacity : n-(j+1) < b (l j)) :
    ∃ z, valid F z n ∧ F.top z n ∧ F.soc z j := by
  obtain ⟨y, hy, he⟩ := F.prepend j x hj hs capacity
  have eq : change x j (x j) = x := by
    funext i
    by_cases h : i = j <;> simp [change, h]
  have hold : F.top (change x j (x j)) n := eq.symm ▸ ht
  obtain ⟨v, hv, hp, hq⟩ := simultaneous (F.add j)
    (F.first j x hj ht) (F.second j x hj hs) (hx j hj) hy
    (fun h => h hold) (fun h => h he)
  exact ⟨change x j v, replace F hx hv, Classical.byContradiction hp,
    Classical.byContradiction hq⟩

theorem descend (high : ∀ j, j < n → n-(j+1) < b (l j))
    {x : Nat → Y} (hx : valid F x n) (ht : F.top x n) :
    ∀ k, k ≤ n → ∃ z, valid F z n ∧ F.top z n ∧ F.soc z (n-k) := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨x, hx, ht, F.emptySoc x⟩
  | succ k ih =>
    intro hk
    obtain ⟨w, hw, tw, sw⟩ := ih (by omega)
    have lt : n-(k+1) < n := by omega
    rw [show n-k = n-(k+1)+1 by omega] at sw
    exact exchange F lt hw tw sw (high _ lt)

theorem both [Zero Y] (low : ∀ j, j < n → j < a (l j))
    (prev : ∀ j, j < n → a (l j - 1) ≤ j)
    (pos : ∀ j, j < n → 0 < l j)
    (cut : ∀ i, 0 < i → n ≤ a (i-1) + b i) :
    ∃ x, valid F x n ∧ F.top x n ∧ F.soc x 0 := by
  obtain ⟨x, hx, ht⟩ := ascend F low n (by omega)
  have high : ∀ j, j < n → n-(j+1) < b (l j) := by
    intro j hj
    have h := cut _ (pos j hj)
    have h' := prev j hj
    omega
  simpa using descend F high hx ht n (by omega)

theorem crossing (base : a 0 = 0) {j e : Nat} (he : j < a e) :
    ∃ i, 0 < i ∧ j < a i ∧ a (i-1) ≤ j := by
  induction e with
  | zero => omega
  | succ i ih =>
    by_cases h : j < a i
    · exact ih h
    · exact ⟨i+1, by omega, he, by simpa using Nat.le_of_not_gt h⟩

/-- Rank capacities suffice for simultaneous independence. The frame family
    allows the socle maps and pools to depend on the choice of lengths. -/
theorem selectBoth [Zero Y] (frames : ∀ lengths : Nat → Nat, Frame Y a b lengths n)
    (base : a 0 = 0) {e : Nat} (enough : n ≤ a e)
    (cut : ∀ i, 0 < i → n ≤ a (i-1) + b i) :
    ∃ lengths x, valid (frames lengths) x n ∧
      (frames lengths).top x n ∧ (frames lengths).soc x 0 := by
  have choose : ∀ j, ∃ i, j < n → (0 < i ∧ j < a i ∧ a (i-1) ≤ j) := by
    intro j
    by_cases h : j < n
    · obtain ⟨i, hi⟩ := crossing base (Nat.lt_of_lt_of_le h enough)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun hj => (h hj).elim⟩
  let lengths := fun j => Classical.choose (choose j)
  have spec : ∀ j, j < n → (0 < lengths j ∧ j < a (lengths j) ∧
      a (lengths j-1) ≤ j) := fun j => Classical.choose_spec (choose j)
  exact ⟨lengths, both (frames lengths) (fun j h => (spec j h).2.1)
    (fun j h => (spec j h).2.2) (fun j h => (spec j h).1) cut⟩

/-- Cost certificate. The inputs for a competitor w are the socle rank u
    of a compressed competitor, a lower bound on cost via exactness,
    and the number s of its chains shorter than each cut i, together
    with the rank bounds on the two groups of chains. The realization
    input extends independent lists and uses the same exact sequence. -/
theorem optimum [Zero Y] {d c baseCost e : Nat} {W : Type} (cost : W → Nat)
    (base : a 0 = 0) (enough : d ≤ a e)
    (cut : ∀ i, 0 < i → c ≤ a (i-1) + b i)
    (attained : ∃ i, 0 < i ∧ a (i-1) + b i = c)
    (compressed : ∀ w, ∃ u, u ≤ d ∧ baseCost + d ≤ cost w + u ∧
      ∀ i, 0 < i → ∃ s, s ≤ a (i-1) ∧ u ≤ s + b i)
    (frames : ∀ lengths : Nat → Nat, Frame Y a b lengths (min c d))
    (extend : ∀ lengths x, valid (frames lengths) x (min c d) →
       (frames lengths).top x (min c d) → (frames lengths).soc x 0 →
       ∃ w, cost w + min c d ≤ baseCost + d) :
    (∃ w, cost w = baseCost + (d-c)) ∧ ∀ w, baseCost + (d-c) ≤ cost w := by
  have lower : ∀ w, baseCost + (d-c) ≤ cost w := by
    intro w
    obtain ⟨i, hi, hc⟩ := attained
    obtain ⟨u, hu, hw, split⟩ := compressed w
    obtain ⟨s, hs, us⟩ := split i hi
    omega
  obtain ⟨lengths, x, hx, ht, hr⟩ := selectBoth frames base
    (Nat.le_trans (Nat.min_le_right _ _) enough)
    (fun i hi => Nat.le_trans (Nat.min_le_left _ _) (cut i hi))
  obtain ⟨w, hw⟩ := extend lengths x hx ht hr
  have := lower w
  exact ⟨⟨w, by omega⟩, lower⟩

end Flags

#print axioms Flags.Cancel
#print axioms Flags.simultaneous
#print axioms Flags.change
#print axioms Flags.valid
#print axioms Flags.replace
#print axioms Flags.ascend
#print axioms Flags.exchange
#print axioms Flags.descend
#print axioms Flags.both
#print axioms Flags.crossing
#print axioms Flags.selectBoth
#print axioms Flags.optimum
