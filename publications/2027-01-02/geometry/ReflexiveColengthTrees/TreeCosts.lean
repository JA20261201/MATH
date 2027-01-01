import Std
/-!
Finite nonempty rooted trees of arbitrary finite arity and depth. Leaf
values specify the desired natural-number profile. Every move has a
nonnegative count and contributes that count to all descendant leaves.
Node weights are positive and weakly increasing away from the root.
Neutral moves can only add a nonnegative cost.
-/
namespace TreeCosts

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + sumFin n (fun i => f i.succ)

def minFin : (n : Nat) → (Fin (n+1) → Nat) → Nat
  | 0, f => f 0
  | n+1, f => min (f 0) (minFin n (fun i => f i.succ))

theorem sumFin_congr (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f 0 + sumFin n (fun i => f i.succ) = g 0 + sumFin n (fun i => g i.succ)
    rw [h 0, ih _ _ (fun i => h i.succ)]

theorem sumFin_mono (n : Nat) (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    change f 0 + sumFin n (fun i => f i.succ) ≤ g 0 + sumFin n (fun i => g i.succ)
    exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

theorem sumFin_add (n : Nat) (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f 0 + g 0 + sumFin n (fun i => f i.succ + g i.succ) =
      (f 0 + sumFin n (fun i => f i.succ)) + (g 0 + sumFin n (fun i => g i.succ))
    rw [ih]
    omega

theorem sumFin_first (n : Nat) (f : Fin (n+1) → Nat) :
    f 0 ≤ sumFin (n+1) f := by
  change f 0 ≤ f 0 + _
  omega

theorem minFin_le (n : Nat) (f : Fin (n+1) → Nat) (i : Fin (n+1)) :
    minFin n f ≤ f i := by
  induction n with
  | zero =>
    have : i = 0 := by apply Fin.ext; omega
    rw [this]
    exact Nat.le_refl _
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih _ j)

theorem le_minFin (n : Nat) (f : Fin (n+1) → Nat) (a : Nat)
    (h : ∀ i, a ≤ f i) : a ≤ minFin n f := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    change a ≤ min (f 0) (minFin n (fun i => f i.succ))
    exact Nat.le_min.mpr ⟨h 0, ih _ (fun i => h i.succ)⟩

-- Every finite arity is admitted (n=0 here is a unary internal vertex).
inductive Tree where
  | leaf : (weight goal : Nat) → Tree
  | node : (weight : Nat) → (n : Nat) → (Fin (n+1) → Tree) → Tree

namespace Tree

def weight : Tree → Nat
  | .leaf w _ => w
  | .node w _ _ => w

def minimum : Tree → Nat
  | .leaf _ g => g
  | .node _ n children => minFin n (fun i => minimum (children i))

def valid : Tree → Prop
  | .leaf w _ => 0 < w
  | .node w _ children =>
      0 < w ∧ ∀ i, w ≤ weight (children i) ∧ valid (children i)

-- A plan is the independent natural multiplicity at each vertex.
abbrev Plan : Tree → Type
  | .leaf _ _ => Nat
  | .node _ _ children => Nat × (∀ i, Plan (children i))

-- The incoming count a is the sum of the strict ancestor counts.
def feasible : (T : Tree) → Nat → Plan T → Prop
  | .leaf _ goal, a, p => a + p = goal
  | .node _ _ children, a, p => ∀ i, feasible (children i) (a+p.1) (p.2 i)

def cost : (T : Tree) → Plan T → Nat
  | .leaf w _, p => w*p
  | .node w n children, p => w*p.1 + sumFin (n+1) (fun i => cost (children i) (p.2 i))

-- Greedy chooses exactly min(goals below) - incoming ancestor count.
def greedy : (T : Tree) → Nat → Plan T
  | .leaf _ goal, a => goal-a
  | .node _ n children, a =>
    let m := minFin n (fun i => minimum (children i))
    (m-a, fun i => greedy (children i) m)

def greedyCost (T : Tree) (a : Nat) : Nat := T.cost (T.greedy a)

theorem feasible_le_minimum (T : Tree) (a : Nat) (p : T.Plan)
    (h : T.feasible a p) : a ≤ T.minimum := by
  induction T generalizing a with
  | leaf w goal =>
    change a + p = goal at h
    change a ≤ goal
    omega
  | node w n children ih =>
    change ∀ i, (children i).feasible (a+p.1) (p.2 i) at h
    change a ≤ minFin n (fun i => (children i).minimum)
    apply le_minFin
    intro i
    have h' := ih i _ _ (h i)
    omega

theorem greedy_feasible (T : Tree) (a : Nat) (ha : a ≤ T.minimum) :
    T.feasible a (T.greedy a) := by
  induction T generalizing a with
  | leaf w goal =>
    change a ≤ goal at ha
    change a + (goal-a) = goal
    omega
  | node w n children ih =>
    let m := minFin n (fun i => (children i).minimum)
    change a ≤ m at ha
    change ∀ i, (children i).feasible (a+(m-a)) ((children i).greedy m)
    have hs : a+(m-a) = m := by omega
    rw [hs]
    intro i
    exact ih i m (minFin_le n _ i)

-- Increasing the ancestor contribution between feasible bounds decreases
-- optimal candidate cost by exactly the root weight times the increase.
theorem greedyCost_shift (T : Tree) (a b : Nat)
    (hab : a ≤ b) (hb : b ≤ T.minimum) :
    T.greedyCost a = T.weight*(b-a) + T.greedyCost b := by
  cases T with
  | leaf w goal =>
    change b ≤ goal at hb
    change w*(goal-a) = w*(b-a)+w*(goal-b)
    rw [← Nat.mul_add]
    have hh : goal-a = b-a+(goal-b) := by omega
    rw [hh]
  | node w n children =>
    let m := minFin n (fun i => (children i).minimum)
    change b ≤ m at hb
    change w*(m-a) + sumFin (n+1) (fun i => (children i).greedyCost m) =
      w*(b-a) + (w*(m-b) + sumFin (n+1) (fun i => (children i).greedyCost m))
    have hh : m-a = b-a+(m-b) := by omega
    rw [hh, Nat.mul_add, Nat.add_assoc]

-- Fundamental theorem: any exact feasible plan is no cheaper than greedy.
theorem greedy_optimal (T : Tree) (hT : T.valid) (a : Nat)
    (p : T.Plan) (hp : T.feasible a p) : T.greedyCost a ≤ T.cost p := by
  induction T generalizing a with
  | leaf w goal =>
    change a+p = goal at hp
    change w*(goal-a) ≤ w*p
    have hh : goal-a = p := by omega
    rw [hh]
    exact Nat.le_refl _
  | node w n children ih =>
    let m := minFin n (fun i => (children i).minimum)
    change 0 < w ∧ ∀ i, w ≤ (children i).weight ∧ (children i).valid at hT
    change ∀ i, (children i).feasible (a+p.1) (p.2 i) at hp
    have hc : a+p.1 ≤ m :=
      le_minFin n _ _ (fun i => (children i).feasible_le_minimum _ _ (hp i))
    have ha : a ≤ m := by omega
    have hchild (i : Fin (n+1)) :
        (children i).greedyCost (a+p.1) ≤ (children i).cost (p.2 i) :=
      ih i (hT.2 i).2 _ _ (hp i)
    have hs (i : Fin (n+1)) :
        (children i).greedyCost (a+p.1) =
          (children i).weight*(m-(a+p.1)) + (children i).greedyCost m :=
      (children i).greedyCost_shift _ _ hc (minFin_le n _ i)
    let extra := m-(a+p.1)
    have hsum :
        sumFin (n+1) (fun i => (children i).weight*extra) +
          sumFin (n+1) (fun i => (children i).greedyCost m) ≤
          sumFin (n+1) (fun i => (children i).cost (p.2 i)) := by
      rw [← sumFin_add]
      apply sumFin_mono
      intro i
      rw [← hs i]
      exact hchild i
    have hpay : w*extra ≤ sumFin (n+1) (fun i => (children i).weight*extra) :=
      Nat.le_trans (Nat.mul_le_mul_right extra (hT.2 0).1) (sumFin_first n (fun i => (children i).weight*extra))
    change w*(m-a) + sumFin (n+1) (fun i => (children i).greedyCost m) ≤
      w*p.1 + sumFin (n+1) (fun i => (children i).cost (p.2 i))
    have hsplit : m-a = p.1+extra := by
      dsimp [extra]
      omega
    rw [hsplit, Nat.mul_add]
    omega

-- A global plan starts with zero incoming count and attains the exact
-- minimum. Nonnegative neutral expenditure cannot improve that bound.
theorem minimum_cost (T : Tree) (hT : T.valid) :
    ∃ p : T.Plan, T.feasible 0 p ∧
      ∀ q : T.Plan, T.feasible 0 q → ∀ neutral : Nat, T.cost p ≤ T.cost q + neutral := by
  refine ⟨T.greedy 0, T.greedy_feasible 0 (Nat.zero_le _), ?_⟩
  intro q hq neutral
  exact Nat.le_trans (T.greedy_optimal hT 0 q hq) (Nat.le_add_right _ _)

end Tree

-- A member is bounded by a finite sum of natural-number costs.
theorem sumFin_member (n : Nat) (f : Fin (n+1) → Nat) (i : Fin (n+1)) :
    f i ≤ sumFin (n+1) f := by
  induction n with
  | zero =>
      have hz : i = 0 := by apply Fin.ext; omega
      rw [hz]
      exact sumFin_first 0 f
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact sumFin_first (n+1) f
      · have hh := ih (fun l => f l.succ) j
        change f j.succ ≤ f 0 + sumFin (n+1) (fun l => f l.succ)
        omega

namespace Tree

def mapGoals (f : Nat → Nat) : Tree → Tree
  | .leaf w g => .leaf w (f g)
  | .node w n c => .node w n (fun i => mapGoals f (c i))

def hasPositive : Tree → Prop
  | .leaf _ g => 0 < g
  | .node _ _ c => ∃ i, hasPositive (c i)

theorem mapGoals_weight (T : Tree) (f : Nat → Nat) :
    (T.mapGoals f).weight = T.weight := by cases T <;> rfl

theorem mapGoals_valid (T : Tree) (f : Nat → Nat) (h : T.valid) :
    (T.mapGoals f).valid := by
  induction T with
  | leaf w g => exact h
  | node w n c ih =>
    change 0 < w ∧ ∀ i, w ≤ (c i).weight ∧ (c i).valid at h
    change 0 < w ∧ ∀ i, w ≤ ((c i).mapGoals f).weight ∧ ((c i).mapGoals f).valid
    refine ⟨h.1, fun i => ⟨?_, ih i (h.2 i).2⟩⟩
    rw [mapGoals_weight]
    exact (h.2 i).1

theorem greedy_positive_bound (T : Tree) (hv : T.valid) (hp : T.hasPositive) :
    T.weight ≤ T.greedyCost 0 := by
  induction T with
  | leaf w g =>
    change 0 < g at hp
    change w ≤ w*(g-0)
    simpa using Nat.mul_le_mul_left w (show 1 ≤ g by omega)
  | node w n c ih =>
    change 0 < w ∧ ∀ i, w ≤ (c i).weight ∧ (c i).valid at hv
    obtain ⟨i,hi⟩ := hp
    let m := minFin n (fun j => (c j).minimum)
    change w ≤ w*(m-0) + sumFin (n+1) (fun j => (c j).greedyCost m)
    by_cases hm : m=0
    · rw [hm]
      simp only [Nat.sub_zero,Nat.mul_zero,Nat.zero_add]
      exact Nat.le_trans (hv.2 i).1
        (Nat.le_trans (ih i (hv.2 i).2 hi)
          (sumFin_member n (fun j => (c j).greedyCost 0) i))
    · have hh : w ≤ w*(m-0) := by
        simpa using Nat.mul_le_mul_left w (show 1 ≤ m by omega)
      omega

theorem allOne_minimum (T : Tree) : (T.mapGoals (fun _ => 1)).minimum = 1 := by
  induction T with
  | leaf w g => rfl
  | node w n c ih =>
    change minFin n (fun i => ((c i).mapGoals (fun _ => 1)).minimum) = 1
    apply Nat.le_antisymm
    · exact Nat.le_trans (minFin_le n _ 0) (Nat.le_of_eq (ih 0))
    · exact le_minFin n _ _ (fun i => Nat.le_of_eq (ih i).symm)

theorem sumFin_zero (n : Nat) (f : Fin n → Nat) (h : ∀ i, f i=0) :
    sumFin n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change f 0 + sumFin n (fun i => f i.succ) = 0
      rw [h 0,ih _ (fun i => h i.succ)]

theorem allOne_cost (T : Tree) (a : Nat) :
    (T.mapGoals (fun _ => 1)).greedyCost a = T.weight*(1-a) := by
  induction T generalizing a with
  | leaf w g => rfl
  | node w n c ih =>
    let m := minFin n (fun i => ((c i).mapGoals (fun _ => 1)).minimum)
    have hm : m = 1 := allOne_minimum (.node w n c)
    change w*(m-a) + sumFin (n+1) (fun i => ((c i).mapGoals (fun _ => 1)).greedyCost m) =
      w*(1-a)
    rw [hm]
    have hz : ∀ i, ((c i).mapGoals (fun _ => 1)).greedyCost 1 = 0 := by
      intro i
      rw [ih i]
      simp
    rw [sumFin_zero _ _ hz, Nat.add_zero]

-- Regard leaf goals 1 and 0 as the two parts of a partition of a full
-- rooted cluster. Each nonempty part costs at least the root weight;
-- the full indicator costs exactly that weight, hence strict subadditivity.
theorem full_cluster_strict (T : Tree) (hv : T.valid)
    (leftNonempty : T.hasPositive)
    (rightNonempty : (T.mapGoals (fun a => 1-a)).hasPositive) :
    (T.mapGoals (fun _ => 1)).greedyCost 0 <
      T.greedyCost 0 + (T.mapGoals (fun a => 1-a)).greedyCost 0 := by
  have h1 := T.greedy_positive_bound hv leftNonempty
  have h2 := (T.mapGoals (fun a => 1-a)).greedy_positive_bound
    (T.mapGoals_valid _ hv) rightNonempty
  rw [T.mapGoals_weight] at h2
  rw [T.allOne_cost]
  simp only [Nat.sub_zero,Nat.mul_one]
  have hw : 0 < T.weight := by
    cases T with
    | leaf w g => exact hv
    | node w n c => exact hv.1
  omega

end Tree

#print axioms Tree.greedy_feasible
#print axioms Tree.greedyCost_shift
#print axioms Tree.greedy_optimal
#print axioms Tree.minimum_cost
#print axioms Tree.greedy_positive_bound
#print axioms Tree.allOne_cost
#print axioms Tree.full_cluster_strict

end TreeCosts
