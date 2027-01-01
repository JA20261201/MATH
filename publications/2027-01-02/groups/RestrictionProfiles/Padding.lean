import Std

/-!
Inversion at an arbitrary fixed positive cohomological degree.

The summand formulas for the joint defect are taken as input. This
certificate proves removal of singular and padding contributions,
and exact recovery of the singular thresholds from the residual data.
The module-theoretic derivation of the defect formula is not included.
-/

namespace Padding

def sum (f : Nat → Int) : List Nat → Int
  | [] => 0
  | l::ls => f l + sum f ls

def countBy (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | l::ls => (if f l then 1 else 0) + countBy f ls

def ramp (d t : Nat) : Int := max 0 ((d:Int)-t)
def cap (w e l : Nat) : Int := (w:Int)*min (e:Int) (l:Int)

def R (m l : Nat) : Nat := m+1-l
def L (m l : Nat) : Nat := m+1+l

def singular (m d : Nat) (right left : List Nat) : Int :=
  sum (fun l => ramp d (R m l)) right + sum (fun l => ramp d (L m l)) left

def reg (w e : Nat) (ls : List Nat) : Int := sum (cap w e) ls

-- p has degree w; q is a different rational point. The two lists
-- record regular lengths at p and q, respectively.
def joint (m w e h : Nat) (right left atP atQ : List Nat) : Int :=
  singular m (w*e+h) right left + reg w e atP + reg 1 h atQ

theorem sum_congr {f g : Nat → Int} {ls : List Nat}
    (h : ∀ l ∈ ls, f l = g l) : sum f ls = sum g ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [sum, h l (List.mem_cons_self ..), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem sum_zero (ls : List Nat) : sum (fun _ => 0) ls = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [sum, ih]

theorem count_sum (f : Nat → Bool) (ls : List Nat) (a : Int) :
    sum (fun l => if f l then a else 0) ls = a*countBy f ls := by
  induction ls with
  | nil => simp [sum, countBy]
  | cons l ls ih =>
    simp only [sum, countBy, Int.natCast_add, Int.mul_add, ih]
    split <;> simp

theorem reg_zero (w : Nat) (ls : List Nat) : reg w 0 ls = 0 := by
  exact (sum_congr (fun l _ => by
    simp [cap, Int.min_eq_left (show (0:Int) ≤ (l:Int) by omega)])).trans (sum_zero _)

theorem reg_saturated (w e e' : Nat) (ls : List Nat)
    (h : ∀ l ∈ ls, l ≤ e) (h' : ∀ l ∈ ls, l ≤ e') : reg w e ls = reg w e' ls := by
  exact sum_congr fun l hm => by
    simp [cap, Int.min_eq_right (show (l:Int) ≤ (e:Int) by have := h l hm; omega),
      Int.min_eq_right (show (l:Int) ≤ (e':Int) by have := h' l hm; omega)]

/-- Compare two equal-degree divisors, the first involving p and q,
the other only q. Saturation at q cancels its contribution. -/
theorem unpad (m w e h : Nat) (right left atP atQ : List Nat)
    (hs : ∀ l ∈ atQ, l ≤ h) :
    joint m w e h right left atP atQ -
      joint m w 0 (w*e+h) right left atP atQ = reg w e atP := by
  have hr := reg_saturated 1 h (w*e+h) atQ hs (fun l hm => by have := hs l hm; omega)
  unfold joint
  rw [Nat.mul_zero, Nat.zero_add, reg_zero, hr]
  omega

/-- All isolated regular cap functions can be recovered by unpadding,
even at a degree too small to separate regular and singular kinks. -/
theorem unpad_unique (m w e h : Nat) (r l p q r' l' p' q' : List Nat)
    (hs : ∀ j ∈ q, j ≤ h)
    (hs' : ∀ j ∈ q', j ≤ h)
    (he : joint m w e h r l p q = joint m w e h r' l' p' q')
    (hz : joint m w 0 (w*e+h) r l p q = joint m w 0 (w*e+h) r' l' p' q') :
    reg w e p = reg w e p' := by
  rw [← unpad m w e h r l p q hs, ← unpad m w e h r' l' p' q' hs', he, hz]

def jump (f : Nat → Int) (d : Nat) : Int := f (d+1) + f (d-1) - 2*f d

theorem jump_add (f g : Nat → Int) (d : Nat) :
    jump (fun i => f i + g i) d = jump f d + jump g d := by
  simp only [jump]
  omega

theorem jump_sum (f : Nat → Nat → Int) (ls : List Nat) (d : Nat) :
    jump (fun i => sum (f i) ls) d = sum (fun l => jump (fun i => f i l) d) ls := by
  induction ls with
  | nil => simp [sum, jump]
  | cons l ls ih =>
    change jump (fun i => f i l + sum (f i) ls) d = _
    rw [jump_add, ih]
    rfl

theorem ramp_jump (d t : Nat) (h : 0<d) :
    jump (fun i => ramp i t) d = if t = d then 1 else 0 := by
  have hm : ((d-1:Nat):Int) = (d:Int)-1 := by omega
  have hp : ((d+1:Nat):Int) = (d:Int)+1 := by omega
  simp only [jump, ramp]
  rw [hm, hp]
  by_cases hlt : t < d
  · rw [Int.max_eq_right (by omega), Int.max_eq_right (by omega), Int.max_eq_right (by omega)]
    simp [Nat.ne_of_lt hlt]
    omega
  by_cases hgt : d < t
  · rw [Int.max_eq_left (by omega), Int.max_eq_left (by omega), Int.max_eq_left (by omega)]
    simp [Nat.ne_of_gt hgt]
  have he : t = d := by omega
  subst t
  rw [Int.max_eq_right (by omega), Int.max_eq_left (by omega), Int.max_eq_right (by omega)]
  omega

theorem singular_jump (m d : Nat) (right left : List Nat) (h : 0<d) :
    jump (fun i => singular m i right left) d =
      (countBy (fun l => decide (R m l = d)) right : Int) +
      (countBy (fun l => decide (L m l = d)) left : Int) := by
  have hR : sum (fun l => jump (fun i => ramp i (R m l)) d) right =
      (countBy (fun l => decide (R m l = d)) right : Int) := by
    have h0 : sum (fun l => jump (fun i => ramp i (R m l)) d) right =
        (1:Int)*countBy (fun l => decide (R m l = d)) right :=
      (sum_congr (fun l _ => by rw [ramp_jump _ _ h]; simp)).trans (count_sum _ _ _)
    simpa using h0
  have hL : sum (fun l => jump (fun i => ramp i (L m l)) d) left =
      (countBy (fun l => decide (L m l = d)) left : Int) := by
    have h0 : sum (fun l => jump (fun i => ramp i (L m l)) d) left =
        (1:Int)*countBy (fun l => decide (L m l = d)) left :=
      (sum_congr (fun l _ => by rw [ramp_jump _ _ h]; simp)).trans (count_sum _ _ _)
    simpa using h0
  simp only [singular]
  rw [jump_add, jump_sum, jump_sum, hR, hL]

/-- The invisible singular kinks at zero are counted by H(1). -/
theorem long_right (m : Nat) (right left : List Nat) :
    singular m 1 right left = (countBy (fun l => decide (m < l)) right : Int) := by
  have hR : sum (fun l => ramp 1 (R m l)) right =
      (1:Int)*countBy (fun l => decide (m < l)) right := by
    refine (sum_congr (fun l _ => ?_)).trans (count_sum _ _ _)
    simp only [ramp, R, Int.natCast_one, decide_eq_true_eq]
    by_cases h : m < l
    · simp [h, show m+1-l = 0 by omega, Int.max_eq_right (show (0:Int) ≤ 1 by decide)]
    · rw [ite_eq_right h, Int.max_eq_left (by omega)]
  have hL : sum (fun l => ramp 1 (L m l)) left = 0 :=
    (sum_congr (fun l _ => by
      simp only [ramp, L, Int.natCast_one]
      exact Int.max_eq_left (by omega))).trans (sum_zero _)
  unfold singular
  rw [hR,hL]
  simp

theorem count_congr {f g : Nat → Bool} {ls : List Nat}
    (h : ∀ l ∈ ls, f l = g l) : countBy f ls = countBy g ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [countBy, h l (List.mem_cons_self ..),
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem count_none (ls : List Nat) :
    countBy (fun _ => false) ls = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [countBy, ih]

/-- Every short right length is individually reconstructed, including
the trivial block length zero. Left lengths must be positive. -/
theorem short_right (m a : Nat) (right left : List Nat)
    (ha : a ≤ m) (hl : ∀ l ∈ left, 0<l) :
    jump (fun i => singular m i right left) (R m a) =
      (countBy (fun l => decide (l = a)) right : Int) := by
  rw [singular_jump _ _ _ _ (by unfold R; omega)]
  have hR : countBy (fun l => decide (R m l = R m a)) right =
      countBy (fun l => decide (l = a)) right := by
    apply count_congr
    intro l _
    have he : R m l = R m a ↔ l = a := by unfold R; omega
    simp [he]
  have hL : countBy (fun l => decide (L m l = R m a)) left = 0 := by
    refine (count_congr (fun l hm => ?_)).trans (count_none _)
    have hne : L m l ≠ R m a := by have := hl l hm; unfold L R; omega
    simp [hne]
  rw [hR, hL]
  simp

theorem all_left (m a : Nat) (right left : List Nat) (ha : 0<a) :
    jump (fun i => singular m i right left) (L m a) =
      (countBy (fun l => decide (l = a)) left : Int) := by
  rw [singular_jump _ _ _ _ (by unfold L; omega)]
  have hL : countBy (fun l => decide (L m l = L m a)) left =
      countBy (fun l => decide (l = a)) left := by
    apply count_congr
    intro l _
    have he : L m l = L m a ↔ l = a := by unfold L; omega
    simp [he]
  have hR : countBy (fun l => decide (R m l = L m a)) right = 0 := by
    refine (count_congr (fun l _ => ?_)).trans (count_none _)
    have hne : R m l ≠ L m a := by unfold R L; omega
    simp [hne]
  rw [hR, hL]
  simp

/-- An obstruction to stronger fixed-degree identification. The whole
singular function is unchanged by clipping right lengths at m+1. -/
theorem clipped_right (m d : Nat) (right left : List Nat) :
    singular m d (right.map (fun l => min l (m+1))) left =
      singular m d right left := by
  have hR : sum (fun l => ramp d (R m l)) (right.map (fun l => min l (m+1))) =
      sum (fun l => ramp d (R m l)) right := by
    induction right with
    | nil => rfl
    | cons l ls ih =>
      simp only [List.map_cons, sum, ih]
      have he : R m (min l (m+1)) = R m l := by unfold R; omega
      rw [he]
  unfold singular
  rw [hR]


/-- The unpadded regular profile has inward second difference equal
to the weight times the block count. -/
theorem cap_jump (w d l : Nat) (h : 0<d) :
    jump (fun i => cap w i l) d = if l = d then -(w:Int) else 0 := by
  have hm : ((d-1:Nat):Int) = (d:Int)-1 := by omega
  have hp : ((d+1:Nat):Int) = (d:Int)+1 := by omega
  simp only [jump, cap]
  rw [hm, hp]
  by_cases hlt : l < d
  · rw [Int.min_eq_right (by omega), Int.min_eq_right (by omega), Int.min_eq_right (by omega)]
    simp [Nat.ne_of_lt hlt]
    omega
  by_cases hgt : d < l
  · rw [Int.min_eq_left (by omega), Int.min_eq_left (by omega), Int.min_eq_left (by omega)]
    simp [Nat.ne_of_gt hgt, Int.mul_add, Int.mul_sub]
    omega
  have he : l = d := by omega
  subst l
  simp [Int.min_self, Int.min_eq_right (show (d:Int) ≤ (d:Int)+1 by omega),
    Int.min_eq_left (show (d:Int)-1 ≤ d by omega), Int.mul_sub]
  omega

theorem reg_count (w d : Nat) (ls : List Nat) (h : 0<d) :
    jump (fun i => reg w i ls) d = -(w:Int)*countBy (fun l => decide (l=d)) ls := by
  simp only [reg]
  rw [jump_sum]
  refine (sum_congr (fun l _ => ?_)).trans (count_sum _ _ _)
  rw [cap_jump _ _ _ h]
  simp

theorem joint_reg_count (m w d h : Nat) (r l p q : List Nat)
    (hd : 0<d) (hs : ∀ j ∈ q, j ≤ h) :
    jump (fun e => joint m w e h r l p q -
      joint m w 0 (w*e+h) r l p q) d =
      -(w:Int)*countBy (fun j => decide (j=d)) p := by
  have he : (fun e => joint m w e h r l p q -
      joint m w 0 (w*e+h) r l p q) = (fun e => reg w e p) :=
    funext fun e => unpad m w e h r l p q hs
  rw [he, reg_count w d p hd]

/-- Equality of padded measurements at just the three adjacent orders
implies equality of the actual regular multiplicities. -/
theorem joint_reg_unique (m w d h : Nat) (r l p q r' l' p' q' : List Nat)
    (hw : 0<w) (hd : 0<d)
    (hs : ∀ j ∈ q, j ≤ h)
    (hs' : ∀ j ∈ q', j ≤ h)
    (hobs : ∀ e, e=d-1 ∨ e=d ∨ e=d+1 →
      joint m w e h r l p q = joint m w e h r' l' p' q' ∧
      joint m w 0 (w*e+h) r l p q = joint m w 0 (w*e+h) r' l' p' q') :
    countBy (fun j => decide (j=d)) p = countBy (fun j => decide (j=d)) p' := by
  have hdiff : jump (fun e => joint m w e h r l p q -
      joint m w 0 (w*e+h) r l p q) d =
    jump (fun e => joint m w e h r' l' p' q' -
      joint m w 0 (w*e+h) r' l' p' q') d := by
    simp only [jump]
    rw [(hobs (d-1) (Or.inl rfl)).1, (hobs (d-1) (Or.inl rfl)).2,
        (hobs d (Or.inr (Or.inl rfl))).1, (hobs d (Or.inr (Or.inl rfl))).2,
        (hobs (d+1) (Or.inr (Or.inr rfl))).1, (hobs (d+1) (Or.inr (Or.inr rfl))).2]
  rw [joint_reg_count _ _ _ _ _ _ _ _ hd hs,
      joint_reg_count _ _ _ _ _ _ _ _ hd hs'] at hdiff
  have hn : -(w:Int) ≠ 0 := by omega
  exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left hn hdiff)

/-- After measuring the regular part at a rational point, subtracting
it leaves the universal singular function. -/
theorem isolate (m w d : Nat) (right left atP atQ : List Nat) :
    joint m w 0 d right left atP atQ - reg 1 d atQ =
      singular m d right left := by
  simp only [joint, Nat.mul_zero, Nat.zero_add, reg_zero]
  omega

end Padding
#print axioms Padding.sum_congr
#print axioms Padding.sum_zero
#print axioms Padding.count_sum
#print axioms Padding.reg_zero
#print axioms Padding.reg_saturated
#print axioms Padding.unpad
#print axioms Padding.unpad_unique
#print axioms Padding.jump_add
#print axioms Padding.jump_sum
#print axioms Padding.ramp_jump
#print axioms Padding.singular_jump
#print axioms Padding.long_right
#print axioms Padding.count_congr
#print axioms Padding.count_none
#print axioms Padding.short_right
#print axioms Padding.all_left
#print axioms Padding.clipped_right
#print axioms Padding.cap_jump
#print axioms Padding.reg_count
#print axioms Padding.joint_reg_count
#print axioms Padding.joint_reg_unique
#print axioms Padding.isolate
