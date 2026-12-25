import Std

namespace SmithProfileThreshold

/-- Total of the excess exponents above a bit threshold. -/
def excess (s : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (a - s) + excess s l

theorem excess_append (s : Nat) (u v : List Nat) :
    excess s (u ++ v) = excess s u + excess s v := by
  induction u with
  | nil => simp [excess]
  | cons a u ih => simp [excess, ih, Nat.add_assoc]

/-- All thresholds majorize the sum of any designated head block;
the head need not have already been sorted. -/
theorem head_le_threshold (head tail : List Nat) (s : Nat) :
    head.sum ≤ head.length * s + excess s (head ++ tail) := by
  induction head with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, List.cons_append, excess, Nat.add_one_mul]
    omega

theorem head_exact (head : List Nat) (s : Nat)
    (h : ∀ a ∈ head, s ≤ a) :
    head.length * s + excess s head = head.sum := by
  induction head with
  | nil => simp [excess]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, excess, Nat.add_one_mul]
    omega

theorem tail_vanishes (tail : List Nat) (s : Nat)
    (h : ∀ a ∈ tail, a ≤ s) : excess s tail = 0 := by
  induction tail with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    simp [excess, Nat.sub_eq_zero_of_le ha, hl]

/-- Value and attainment of the integer threshold minimum, whenever t
separates the H chosen exponents from the remaining exponents. -/
theorem attained_profile_min (head tail : List Nat) (t : Nat)
    (hh : ∀ a ∈ head, t ≤ a) (ht : ∀ a ∈ tail, a ≤ t) :
    head.length * t + excess t (head ++ tail) = head.sum ∧
    ∀ s : Nat, head.sum ≤ head.length * s + excess s (head ++ tail) := by
  constructor
  · rw [excess_append, tail_vanishes tail t ht, Nat.add_zero, head_exact head t hh]
  · exact head_le_threshold head tail

/-- A complementary exponent in the quotient and the ambient capacity
for its paired subgroup exponent must jointly reach m. -/
theorem paired_capacity (m k n r : Nat) (hn : k ≤ n) (hr : m - k ≤ r) :
    m ≤ n + r := by omega


/-- Maximum, with the empty tail assigned threshold zero. -/
def maxBit : List Nat → Nat
  | [] => 0
  | a :: l => max a (maxBit l)

theorem le_maxBit (l : List Nat) : ∀ a ∈ l, a ≤ maxBit l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih a h) (Nat.le_max_right _ _)

theorem maxBit_le (l : List Nat) (c : Nat) (h : ∀ a ∈ l, a ≤ c) : maxBit l ≤ c := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact Nat.max_le.mpr ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

/-- The head contains H largest exponents whenever it dominates the tail:
no extra attainment assumption is required, including when either list is empty. -/
theorem top_capacity_exact (head tail : List Nat)
    (h : ∀ a ∈ head, ∀ b ∈ tail, b ≤ a) :
    ∃ t : Nat, head.length * t + excess t (head ++ tail) = head.sum ∧
    ∀ s : Nat, head.sum ≤ head.length * s + excess s (head ++ tail) :=
  ⟨maxBit tail, attained_profile_min head tail (maxBit tail)
    (fun a ha => maxBit_le tail a (h a ha)) (le_maxBit tail)⟩

/-- Number of cyclic factors strictly longer than s. -/
def above (s : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (if s < a then 1 else 0) + above s l

theorem excess_step (l : List Nat) (s : Nat) :
    excess s l = excess (s+1) l + above s l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [excess, above]
    split <;> omega

/-- The threshold objective decreases strictly on its next bit step precisely
while more than H cyclic factors survive at the current bit level. -/
theorem improves_next_iff (l : List Nat) (h s : Nat) :
    h * (s+1) + excess (s+1) l < h * s + excess s l ↔ h < above s l := by
  rw [excess_step l s, Nat.mul_add, Nat.mul_one]
  omega

/-- In the example with two cyclic factors of length one after truncation,
all even bit thresholds cost at least two whereas threshold one costs one. -/
theorem strict_bit_example :
    (1 + excess 1 [1,1] = 1) ∧ ∀ k : Nat, 2 ≤ 2*k + excess (2*k) [1,1] := by
  constructor
  · decide
  · intro k
    cases k with
    | zero => decide
    | succ k => omega


/-- Count factors attaining (not strictly exceeding) the indicated bit length. -/
def countAtLeast (t : Nat) : List Nat → Nat
  | [] => 0
  | a :: l => (if t ≤ a then 1 else 0) + countAtLeast t l

/-- Given paired nil/residual capacities, every target slot is paid for
on at least one side at every complementary bit cut. The count allows
overlap, so no assumption of disjointness is needed. -/
theorem bottleneck_count (pairs : List (Nat × Nat)) (m t : Nat) (ht : t ≤ m)
    (h : ∀ p ∈ pairs, m ≤ p.1 + p.2) :
    pairs.length ≤ countAtLeast t (pairs.map Prod.fst) +
       countAtLeast (m - t + 1) (pairs.map Prod.snd) := by
  induction pairs with
  | nil => simp [countAtLeast]
  | cons p ps ih =>
    have hp := h p (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.map_cons, countAtLeast]
    split <;> split <;> omega

#print axioms attained_profile_min
#print axioms paired_capacity
#print axioms top_capacity_exact
#print axioms improves_next_iff
#print axioms strict_bit_example
#print axioms bottleneck_count

end SmithProfileThreshold
