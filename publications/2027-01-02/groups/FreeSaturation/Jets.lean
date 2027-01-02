import Std

/- Smith and Jordan bookkeeping for the two-layer test at s = 2r.
   The matrix-theoretic input consists of identities on lists of
   invariant factors. No ordering of the lists is required. -/
namespace Jets

/-- Excess valuation beyond one per positive exponent. -/
def excess (xs : List Nat) : Nat := (xs.map (fun x => x - 1)).sum

/-- Total shortfall of the blocks strictly shorter than r
    from the largest such length. -/
def shortfall (r : Nat) (ls : List Nat) : Nat :=
  (ls.map (fun x => r - 1 - x)).sum

theorem smith_balance (xs : List Nat) :
    xs.sum + xs.count 0 = xs.length + excess xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold excess at *
    cases x with
    | zero => simp; omega
    | succ n => simp; omega

theorem smith_exact (xs : List Nat) :
    excess xs = 0 ↔ ∀ x ∈ xs, x ≤ 1 := by
  induction xs with
  | nil => simp [excess]
  | cons x xs ih =>
    have eq : excess (x :: xs) = (x - 1) + excess xs := rfl
    rw [eq, Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
    apply and_congr_left; intro _
    omega

theorem jordan_balance {r : Nat} (hr : 1 ≤ r) (ls : List Nat)
    (hl : ∀ l ∈ ls, l ≤ r) :
    ls.sum + shortfall r ls = (r - 1) * ls.length + ls.count r := by
  induction ls with
  | nil => simp [shortfall]
  | cons l ls ih =>
    rw [List.forall_mem_cons] at hl
    specialize ih hl.2
    have eq : shortfall r (l :: ls) = (r - 1 - l) + shortfall r ls := rfl
    rw [eq, List.sum_cons, List.length_cons, Nat.mul_succ, List.count_cons]
    by_cases h : l = r
    · simp [h]; omega
    · simp [h]; omega

theorem jordan_exact {r : Nat} (ls : List Nat)
    (hl : ∀ l ∈ ls, l ≤ r) :
    shortfall r ls = 0 ↔ ∀ l ∈ ls, l = r - 1 ∨ l = r := by
  induction ls with
  | nil => simp [shortfall]
  | cons l ls ih =>
    rw [List.forall_mem_cons] at hl
    have eq : shortfall r (l :: ls) = (r - 1 - l) + shortfall r ls := rfl
    rw [eq, Nat.add_eq_zero_iff, ih hl.2, List.forall_mem_cons]
    apply and_congr_left; intro _
    omega

/-- The lists are the block lengths of C mod t, the Smith exponents of C,
    and the Smith exponents of its (r-1)-st power, respectively. -/
structure Data (r : Nat) (ls xs ys : List Nat) : Prop where
  bound : ∀ l ∈ ls, l ≤ r
  dimC : xs.length = ls.sum
  dimPower : ys.length = ls.sum
  nullity : xs.count 0 + ls.length = xs.length
  powerRank : ys.count 0 = ls.count r
  detPower : ys.sum = (r - 1) * xs.sum

theorem determinant {r : Nat} {ls xs ys : List Nat} (h : Data r ls xs ys) :
    xs.sum = ls.length + excess xs := by
  have hn := h.nullity
  have hs := smith_balance xs
  omega

theorem determinant_bound {r : Nat} {ls xs ys : List Nat} (h : Data r ls xs ys) :
    ls.length ≤ xs.sum := by
  rw [determinant h]
  omega

/-- Exact defect, including the obstruction when some power exponents
    exceed one: the two sources of loss cannot cancel. -/
theorem defect {r : Nat} {ls xs ys : List Nat} (hr : 1 ≤ r)
    (h : Data r ls xs ys) :
    excess ys = shortfall r ls + (r - 1) * excess xs := by
  have js := jordan_balance hr ls h.bound
  have ss := smith_balance ys
  rw [h.dimPower, h.powerRank, h.detPower, determinant h, Nat.mul_add] at ss
  omega

theorem jet_iff {r : Nat} {ls xs ys : List Nat} (hr : 2 ≤ r)
    (h : Data r ls xs ys) :
    (∀ y ∈ ys, y ≤ 1) ↔
      (∀ l ∈ ls, l = r - 1 ∨ l = r) ∧ xs.sum = ls.length := by
  rw [← smith_exact, ← jordan_exact ls h.bound, defect (by omega) h,
    Nat.add_eq_zero_iff, Nat.mul_eq_zero, determinant h]
  apply and_congr_right; intro _
  omega

theorem jet_smith_iff {r : Nat} {ls xs ys : List Nat} (hr : 2 ≤ r)
    (h : Data r ls xs ys) :
    (∀ y ∈ ys, y ≤ 1) ↔
      (∀ l ∈ ls, l = r - 1 ∨ l = r) ∧ ∀ x ∈ xs, x ≤ 1 := by
  rw [jet_iff hr h, ← smith_exact, determinant h]
  apply and_congr_right; intro _
  omega

end Jets

#print axioms Jets.excess
#print axioms Jets.shortfall
#print axioms Jets.smith_balance
#print axioms Jets.smith_exact
#print axioms Jets.jordan_balance
#print axioms Jets.jordan_exact
#print axioms Jets.determinant
#print axioms Jets.determinant_bound
#print axioms Jets.defect
#print axioms Jets.jet_iff
#print axioms Jets.jet_smith_iff
