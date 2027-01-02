import Std

/- Signed-coordinate proof for the shifted block. Positions x >= 0 are
   cycle columns. Positions -L <= x < 0 represent z_(x+m). Parameter
   T is r-1. All path exponents below are adjusted by subtracting q
   per step; the unit input is treated separately at the end.
   The inverse witness v*b = C*m+1 and size hypotheses are inputs.
   This is not a formalization of the cohomology calculation. -/
namespace Potential

structure Block where
  q : Int
  a : Int
  b : Int
  m : Int
  W : Int
  L : Int
  v : Int
  C : Int
  T : Nat
  hq : 3 ≤ q
  hb : 1 ≤ b
  hw : 1 ≤ W
  hm : W + b < m
  hd : 1 ≤ a - 2*b
  hu : a - 2*b ≤ W
  hl : 0 ≤ L
  hL : L ≤ W
  cover : min b W ≤ L
  inv : v*b = C*m+1
  time : (T : Int)*b = a*m+W
  gap : (2*q+5)*(b*W) < (a-2*b)*m

variable (p : Block)

def scale := p.b*p.W

def slope := p.C*p.W - (p.a-2*p.b)

def jump := (p.a-2*p.b)*p.m+p.W

def roundUp (x : Int) : Int := - ((-(slope p*x)) / scale p)

def err (x : Int) := scale p * roundUp p x - slope p*x

theorem scale_pos : 0 < scale p := Int.mul_pos p.hb p.hw

theorem residual (x : Int) : 0 ≤ err p x ∧ err p x < scale p := by
  have h := scale_pos p
  have h1 := Int.emod_nonneg (-(slope p*x)) (Int.ne_of_gt h)
  have h2 := Int.emod_lt_of_pos (-(slope p*x)) h
  have h3 := Int.emod_add_mul_ediv (-(slope p*x)) (scale p)
  unfold err roundUp
  rw [Int.mul_neg]
  omega

def turn (x : Int) : Int := if x+p.b < p.m then 0 else 1

def next (x : Int) : Int := x+p.b-turn p x*p.m

def edge (x : Int) : Int :=
  -p.C + turn p x*p.v + roundUp p (next p x) - roundUp p x

def valid (x : Int) : Prop := -p.L ≤ x ∧ x < p.m

theorem next_range {x : Int} (h : valid p x) : valid p (next p x) := by
  have := p.hb
  have := p.hm
  have := p.hw
  have := p.hl
  unfold valid next turn at *
  split <;> simp only [Int.zero_mul,Int.one_mul] <;> omega

theorem edge_formula (x : Int) : scale p * edge p x =
    turn p x * jump p - (p.a-2*p.b)*p.b + err p (next p x) - err p x := by
  have hi := p.inv
  unfold edge jump err scale slope next
  grind

theorem one_step (x : Int) : -1 ≤ edge p x ∧ edge p x ≤ p.m+1 := by
  have hu := Int.mul_le_mul_of_nonneg_right p.hu (show 0 ≤ p.b by have := p.hb; omega)
  rw [Int.mul_comm p.W p.b] at hu
  have h0 : 0 ≤ (p.a-2*p.b)*p.b := Int.mul_nonneg
    (by have := p.hd; omega) (by have := p.hb; omega)
  have hm : 0 ≤ p.m := by have := p.hm; have := p.hb; have := p.hw; omega
  have hs := scale_pos p
  have hw : p.W ≤ scale p := by
    have := Int.mul_le_mul_of_nonneg_right p.hb (show 0 ≤ p.W by have := p.hw; omega)
    unfold scale; omega
  have hj : jump p ≤ scale p * (p.m+1) := by
    have := Int.mul_le_mul_of_nonneg_right
      (show p.a-2*p.b ≤ scale p from Int.le_trans p.hu hw) hm
    unfold jump; rw [Int.mul_add,Int.mul_one]; omega
  have hp : 0 ≤ jump p := by
    have := Int.mul_nonneg (show 0 ≤ p.a-2*p.b by have := p.hd; omega) hm
    unfold jump; have := p.hw; omega
  have hv := edge_formula p x
  have hx := residual p x
  have hy := residual p (next p x)
  have ht : turn p x = 0 ∨ turn p x = 1 := by unfold turn; split <;> simp
  have ht' : 0 ≤ turn p x * jump p ∧ turn p x * jump p ≤ jump p := by
    rcases ht with h | h <;> rw [h] <;> simp [hp]
  change (p.a-2*p.b)*p.b ≤ scale p at hu
  constructor
  · apply Classical.byContradiction; intro h
    have h' := Int.mul_le_mul_of_nonneg_left (show edge p x ≤ -2 by omega) (Int.le_of_lt hs)
    omega
  · apply Classical.byContradiction; intro h
    have h' := Int.mul_le_mul_of_nonneg_left (show p.m+1+1 ≤ edge p x by omega) (Int.le_of_lt hs)
    rw [Int.mul_add _ (p.m+1) 1,Int.mul_one] at h'
    omega

theorem light {x : Int} (h : x+p.b < p.m) : edge p x ≤ 0 := by
  have hv := edge_formula p x
  rw [show turn p x = 0 from ite_eq_left h, Int.zero_mul] at hv
  have := residual p x
  have := residual p (next p x)
  have := Int.mul_nonneg (show 0 ≤ p.a-2*p.b by have := p.hd; omega)
    (show 0 ≤ p.b by have := p.hb; omega)
  apply Classical.byContradiction; intro hc
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ edge p x by omega)
    (Int.le_of_lt (scale_pos p))
  omega

theorem heavy {x : Int} (h : p.m ≤ x+p.b) : 2*p.q+4 ≤ edge p x := by
  have hv := edge_formula p x
  rw [show turn p x = 1 from ite_eq_right (by omega),Int.one_mul] at hv
  have := residual p x
  have := residual p (next p x)
  have hu := Int.mul_le_mul_of_nonneg_right p.hu (show 0 ≤ p.b by have := p.hb; omega)
  rw [Int.mul_comm p.W p.b] at hu
  change (p.a-2*p.b)*p.b ≤ scale p at hu
  have hg := p.gap
  change (2*p.q+5)*scale p < _ at hg
  rw [Int.mul_comm, Int.mul_add,Int.mul_comm (scale p) 5] at hg
  apply Classical.byContradiction; intro hc
  have hc' := Int.mul_le_mul_of_nonneg_left (show edge p x ≤ 2*p.q+3 by omega)
    (Int.le_of_lt (scale_pos p))
  rw [Int.mul_add] at hc'
  unfold jump at hv
  have := p.hw
  omega

def atStep (x : Int) : Nat → Int
  | 0 => x
  | n+1 => next p (atStep x n)

def wraps (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => wraps x n + turn p (atStep p x n)

def adjust (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => adjust x n + edge p (atStep p x n)

theorem position (x : Int) (n : Nat) :
    atStep p x n = x + (n : Int)*p.b - wraps p x n*p.m := by
  induction n with
  | zero => simp [atStep,wraps]
  | succ n ih =>
    rw [atStep, next, wraps, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_mul]
    omega

theorem telescope (x : Int) (n : Nat) :
    scale p * adjust p x n = wraps p x n * jump p -
      (n : Int)*((p.a-2*p.b)*p.b) + err p (atStep p x n) - err p x := by
  induction n with
  | zero => simp [adjust,wraps,atStep]
  | succ n ih =>
    rw [adjust, Int.mul_add, ih, edge_formula, wraps, Int.add_mul, Int.natCast_succ,
      Int.add_mul, Int.one_mul, atStep]
    omega

theorem path_bounds {x : Int} (hx : valid p x) (n : Nat) :
    valid p (atStep p x n) ∧ (0 ≤ atStep p x n ∨ atStep p x n = x+(n:Int)*p.b) := by
  induction n with
  | zero => simp [atStep,hx]
  | succ n ih =>
    rw [atStep]
    refine ⟨next_range p ih.1, ?_⟩
    have hi := ih.2
    have hb := p.hb
    unfold next turn
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
    split <;> simp only [Int.zero_mul, Int.one_mul] <;> omega

theorem time_large : p.m < (p.T : Int) := by
  have hm : 0 < p.m := by have := p.hm; have := p.hb; have := p.hw; omega
  have hb := p.hb
  have hs := Int.mul_le_mul_of_nonneg_right
    (show p.b ≤ p.a by have := p.hd; omega) (Int.le_of_lt hm)
  apply Int.lt_of_mul_lt_mul_left (a:=p.b) _ (by omega)
  rw [Int.mul_comm p.b (p.T : Int), p.time]
  have := p.hw
  omega

theorem endpoint {x : Int} (hx : valid p x) :
    0 ≤ atStep p x p.T ∧ atStep p x p.T < p.m := by
  obtain ⟨hr,ho⟩ := path_bounds p hx p.T
  have := time_large p
  have := Int.mul_le_mul_of_nonneg_left p.hb (show 0 ≤ (p.T : Int) by omega)
  have := p.hm
  have := p.hL
  have := p.hb
  unfold valid at *
  omega

theorem unique_turns (h : Int) {x : Int} (hx : valid p x)
    (he : 0 ≤ x+(p.T:Int)*p.b-h*p.m ∧ x+(p.T:Int)*p.b-h*p.m < p.m) :
    wraps p x p.T = h := by
  have ht := endpoint p hx
  rw [position] at ht
  have hm : 0 ≤ p.m := by omega
  rcases Int.lt_trichotomy (wraps p x p.T) h with h' | h' | h'
  · have := Int.mul_le_mul_of_nonneg_right (show wraps p x p.T + 1 ≤ h by omega) hm
    rw [Int.add_mul, Int.one_mul] at this
    omega
  · exact h'
  · have := Int.mul_le_mul_of_nonneg_right (show h + 1 ≤ wraps p x p.T by omega) hm
    rw [Int.add_mul, Int.one_mul] at this
    omega

theorem center :
    p.a * jump p - (p.T:Int)*((p.a-2*p.b)*p.b) = 2 * scale p := by
  have h := p.time
  unfold jump scale
  grind

theorem early {x : Int} (hx : valid p x) (h : x+p.W < p.m) :
    atStep p x p.T = x+p.W ∧ adjust p x p.T = 2 := by
  have hg := p.hL
  have hw : wraps p x p.T = p.a := by
    apply unique_turns p p.a hx
    rw [p.time]
    unfold valid at hx
    omega
  have ht := telescope p x p.T
  rw [hw, center] at ht
  have := residual p (atStep p x p.T)
  have := residual p x
  have hs := Int.le_of_lt (scale_pos p)
  constructor
  · rw [position, hw, p.time]; omega
  · rcases Int.lt_trichotomy (adjust p x p.T) 2 with l | e | r
    · have := Int.mul_le_mul_of_nonneg_left (show adjust p x p.T ≤ 1 by omega) hs
      omega
    · exact e
    · have := Int.mul_le_mul_of_nonneg_left (show 3 ≤ adjust p x p.T by omega) hs
      omega

theorem late {x : Int} (hx : valid p x) (h : p.m ≤ x+p.W) :
    atStep p x p.T = x+p.W-p.m ∧ 2*p.q+6 < adjust p x p.T := by
  have hb := p.hb
  have hm := p.hm
  have hw : wraps p x p.T = p.a+1 := by
    apply unique_turns p (p.a+1) hx
    rw [p.time, Int.add_mul, Int.one_mul]
    unfold valid at hx
    omega
  constructor
  · rw [position, hw, p.time, Int.add_mul, Int.one_mul]; omega
  · have ht := telescope p x p.T
    rw [hw, Int.add_mul, Int.one_mul] at ht
    have hc := center p
    have hg : (2*p.q+5) * scale p < jump p := by
      unfold jump scale; have := p.gap; have := p.hw; omega
    rw [Int.mul_comm, Int.mul_add] at hg
    have := residual p (atStep p x p.T)
    have := residual p x
    apply Classical.byContradiction; intro ha
    have hv := Int.mul_le_mul_of_nonneg_left (show adjust p x p.T ≤ 2*p.q+6 by omega)
      (Int.le_of_lt (scale_pos p))
    rw [Int.mul_add] at hv
    omega

theorem live {x : Int} (hx : valid p x) :
    adjust p x p.T < p.q ↔ x+p.W < p.m := by
  have := p.hq
  by_cases h : x+p.W < p.m
  · have := (early p hx h).2; omega
  · have := (late p hx (by omega)).2; omega

theorem complete_turn {x : Int} (hx : valid p x) :
    0 < adjust p x (p.T+1) := by
  rw [adjust]
  have := one_step p (atStep p x p.T)
  have := p.hq
  by_cases h : x+p.W < p.m
  · have := (early p hx h).2; omega
  · have := (late p hx (by omega)).2; omega

/- A y-column moves to j+b with zero weight. Once the cycle is
   entered, its path coincides with that from j, except for the
   initial cost. -/
def isUnit (j : Int) : Prop := p.m-p.W ≤ j ∧ j < p.m-p.b

def unitAdjust (j : Int) : Nat → Int
  | 0 => 0
  | n+1 => -p.q + adjust p (j+p.b) n

theorem suffix (x : Int) (n : Nat) :
    atStep p x (n+1) = atStep p (next p x) n ∧
    adjust p x (n+1) = edge p x + adjust p (next p x) n := by
  induction n with
  | zero => simp [atStep, adjust]
  | succ n ih =>
    rw [atStep, adjust, ih.1, ih.2, adjust, atStep]
    omega

theorem unit_cost {j : Int} (h : isUnit p j) {n : Nat} (hn : 0 < n) :
    unitAdjust p j n = adjust p j n - (p.q + edge p j) := by
  have he : next p j = j+p.b := by
    unfold next turn
    rw [ite_eq_left (show j+p.b < p.m by unfold isUnit at h; omega)]
    simp
  cases n with
  | zero => omega
  | succ k =>
    rw [unitAdjust,(suffix p j k).2, he]
    omega

theorem unit_dead {j : Int} (h : isUnit p j) :
    p.q ≤ unitAdjust p j p.T ∧ 0 < unitAdjust p j (p.T+1) := by
  have := p.hm
  have := p.hb
  have := p.hw
  have := p.hl
  have := p.hq
  have := time_large p
  have ht := unit_cost p h (n:=p.T) (by omega)
  have hr := unit_cost p h (n:=p.T+1) (by omega)
  rw [adjust] at hr
  unfold isUnit at h
  have := light p (x:=j) (by omega)
  have := one_step p (atStep p j p.T)
  have := (late p (x:=j) (by unfold valid; omega) (by omega)).2
  omega

theorem edge_range (x : Int) :
    0 < p.q + edge p x ∧ p.q + edge p x < p.q*((p.T:Int)+1) := by
  have := p.hq
  have := time_large p
  have := one_step p x
  have h := Int.mul_le_mul_of_nonneg_right p.hq (show 0 ≤ (p.T:Int) by omega)
  have := p.hb
  have := p.hw
  have := p.hm
  rw [Int.mul_add,Int.mul_one]
  omega

theorem collisions {x y : Int} (hx : valid p x) (hy : valid p y) (lt : x < y) :
    next p x = next p y ↔ y = x+p.m ∧ p.m ≤ y+p.b := by
  have := p.hm
  have := p.hb
  have := p.hL
  unfold valid at *
  unfold next turn
  repeat' split
  all_goals simp only [Int.zero_mul, Int.one_mul]; omega

theorem unit_row {j x : Int} (h : isUnit p j) (hx : valid p x) :
    next p x = j+p.b ↔ x = j := by
  have := p.hm
  have := p.hb
  unfold isUnit at h
  unfold valid at hx
  unfold next turn
  split <;> simp only [Int.zero_mul,Int.one_mul] <;> omega

theorem replacement {j : Int} (hj : valid p j) (bad : p.m ≤ j+p.W)
    (nonunit : ¬ isUnit p j) :
    valid p (j-p.m) ∧ next p (j-p.m) = next p j ∧ edge p (j-p.m) < edge p j := by
  have := p.hm
  have := p.hb
  have := p.hw
  have := p.hq
  have := p.cover
  unfold isUnit at nonunit
  have hr : valid p (j-p.m) := by unfold valid at *; omega
  have := heavy p (x:=j) (by omega)
  have := light p (x:=j-p.m) (by unfold valid at hj; omega)
  exact ⟨hr,(collisions p hr hj (by omega)).mpr (by omega), by omega⟩

theorem live_rows {x y : Int} (hx : valid p x) (hy : valid p y)
    (lx : adjust p x p.T < p.q) (ly : adjust p y p.T < p.q) :
    atStep p x p.T = atStep p y p.T ↔ x = y := by
  rw [(early p hx ((live p hx).mp lx)).1, (early p hy ((live p hy).mp ly)).1]
  omega

theorem counts :
    (p.m-p.W) - (-p.L) = p.m-p.W+p.L ∧
    (p.m+p.L+max 0 ((p.m-p.b)-(p.m-p.W))) - (p.m-p.W+p.L)
      = 2*p.W-min p.W p.b := by omega

end Potential
#print axioms Potential.scale
#print axioms Potential.slope
#print axioms Potential.jump
#print axioms Potential.roundUp
#print axioms Potential.err
#print axioms Potential.scale_pos
#print axioms Potential.residual
#print axioms Potential.turn
#print axioms Potential.next
#print axioms Potential.edge
#print axioms Potential.valid
#print axioms Potential.next_range
#print axioms Potential.edge_formula
#print axioms Potential.one_step
#print axioms Potential.light
#print axioms Potential.heavy
#print axioms Potential.atStep
#print axioms Potential.wraps
#print axioms Potential.adjust
#print axioms Potential.position
#print axioms Potential.telescope
#print axioms Potential.path_bounds
#print axioms Potential.time_large
#print axioms Potential.endpoint
#print axioms Potential.unique_turns
#print axioms Potential.center
#print axioms Potential.early
#print axioms Potential.late
#print axioms Potential.live
#print axioms Potential.complete_turn
#print axioms Potential.isUnit
#print axioms Potential.unitAdjust
#print axioms Potential.suffix
#print axioms Potential.unit_cost
#print axioms Potential.unit_dead
#print axioms Potential.edge_range
#print axioms Potential.collisions
#print axioms Potential.unit_row
#print axioms Potential.replacement
#print axioms Potential.live_rows
#print axioms Potential.counts
