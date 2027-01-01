import Std

namespace ShiftWindow

-- Minimal scalar laws used by leading-pivot triangular independence.
-- No additive inverses, commutativity, associativity, or field-specific
-- operations are needed. In particular this applies to any field.
structure Ops (K : Type) where
  zero : K
  add : K → K → K
  mul : K → K → K
  add_zero : ∀ x, add x zero = x
  zero_add : ∀ x, add zero x = x
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  no_zero_divisors : ∀ x y, mul x y = zero → x = zero ∨ y = zero

def sum (ops : Ops K) (f : Nat → K) : Nat → K
  | 0 => ops.zero
  | n+1 => ops.add (sum ops f n) (f n)

theorem sum_zero (ops : Ops K) (f : Nat → K) (n : Nat)
    (h : ∀ k, k < n → f k = ops.zero) : sum ops f n = ops.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ops.add (sum ops f n) (f n) = ops.zero
    rw [ih (fun k hk => h k (by omega)), h n (by omega), ops.add_zero]

theorem sum_single (ops : Ops K) (f : Nat → K) (n i : Nat)
    (hi : i < n) (h : ∀ k, k < n → k ≠ i → f k = ops.zero) :
    sum ops f n = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ops.add (sum ops f n) (f n) = f i
    by_cases he : i = n
    · subst i
      rw [sum_zero ops f n (fun k hk => h k (by omega) (by omega)), ops.zero_add]
    · have hii : i < n := by omega
      rw [ih hii (fun k hk hn => h k (by omega) hn),
          h n (by omega) (by omega), ops.add_zero]

-- Row i is shifted to the right by i positions, retaining exactly its
-- original m entries. Zero is placed outside that shifted window.
def shifted (ops : Ops K) (m : Nat) (a : Nat → Nat → K) (i col : Nat) : K :=
  if i ≤ col ∧ col-i < m then a i (col-i) else ops.zero

theorem shifted_pivot (ops : Ops K) (m j i : Nat) (a : Nat → Nat → K)
    (hj : j < m) : shifted ops m a i (j+i) = a i j := by
  have hi : i ≤ j+i ∧ j+i-i < m := by omega
  simp only [shifted, ite_eq_left hi]
  rw [show j+i-i=j by omega]

-- Later rows have zero coefficient in an earlier shifted leading column.
theorem shifted_later_zero (ops : Ops K) (m j i k : Nat) (a : Nat → Nat → K)
    (hik : i < k) (hbefore : ∀ l, l < j → a k l = ops.zero) :
    shifted ops m a k (j+i) = ops.zero := by
  by_cases hw : k ≤ j+i ∧ j+i-k < m
  · rw [shifted, ite_eq_left hw]
    exact hbefore _ (by omega)
  · rw [shifted, ite_eq_right hw]

theorem shifted_zero_row (ops : Ops K) (m i col : Nat) (a : Nat → Nat → K)
    (hrow : ∀ j, j < m → a i j = ops.zero) :
    shifted ops m a i col = ops.zero := by
  by_cases hw : i ≤ col ∧ col-i < m
  · rw [shifted, ite_eq_left hw]
    exact hrow _ hw.2
  · rw [shifted, ite_eq_right hw]

-- The shifted leading positions of all active rows lie within the
-- prescribed m+d-1 columns (including the extreme edge cases).
theorem pivot_in_window (m d r j i : Nat) (hjd : j < m)
    (hrd : r ≤ d) (hi : i < r) : j+i < m+d-1 := by omega

-- The key triangular-independence lemma. A linear relation checked
-- column-by-column on the exact m+d-1 window forces all coefficients
-- corresponding to active rows to vanish.
theorem independent_active_rows (ops : Ops K) (m d r j : Nat)
    (a : Nat → Nat → K) (coeff : Nat → K)
    (hj : j < m) (hr : r ≤ d)
    (hbefore : ∀ i, i < r → ∀ l, l < j → a i l = ops.zero)
    (hpivot : ∀ i, i < r → a i j ≠ ops.zero)
    (htail : ∀ i, r ≤ i → i < d → ∀ l, l < m → a i l = ops.zero)
    (relation : ∀ col, col < m+d-1 →
      sum ops (fun k => ops.mul (coeff k) (shifted ops m a k col)) d = ops.zero) :
    ∀ i, i < r → coeff i = ops.zero := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    let f : Nat → K := fun k => ops.mul (coeff k) (shifted ops m a k (j+i))
    have hcol : j+i < m+d-1 := pivot_in_window m d r j i hj hr hi
    have hsum : sum ops f d = ops.zero := relation (j+i) hcol
    have hothers : ∀ k, k < d → k ≠ i → f k = ops.zero := by
      intro k hk hki
      by_cases hlt : k < i
      · have hc := ih k hlt (by omega : k < r)
        change ops.mul (coeff k) (shifted ops m a k (j+i)) = ops.zero
        rw [hc, ops.zero_mul]
      · have hik : i < k := by omega
        have hz : shifted ops m a k (j+i) = ops.zero := by
          by_cases hkr : k < r
          · exact shifted_later_zero ops m j i k a hik (hbefore k hkr)
          · exact shifted_zero_row ops m k (j+i) a (htail k (by omega) hk)
        change ops.mul (coeff k) (shifted ops m a k (j+i)) = ops.zero
        rw [hz, ops.mul_zero]
    have hsingle := sum_single ops f d i (by omega) hothers
    have hf : f i = ops.zero := hsingle.symm.trans hsum
    change ops.mul (coeff i) (shifted ops m a i (j+i)) = ops.zero at hf
    rw [shifted_pivot ops m j i a hj] at hf
    exact (ops.no_zero_divisors _ _ hf).resolve_right (hpivot i hi)

-- Complete finite window statement: active rows are independent and all
-- the remaining rows are zero throughout the window. It does not assume
-- independence or use finite-size tests.
theorem shifted_window (ops : Ops K) (m d r j : Nat) (a : Nat → Nat → K)
    (hj : j < m) (hr : r ≤ d)
    (hbefore : ∀ i, i < r → ∀ l, l < j → a i l = ops.zero)
    (hpivot : ∀ i, i < r → a i j ≠ ops.zero)
    (htail : ∀ i, r ≤ i → i < d → ∀ l, l < m → a i l = ops.zero) :
    (∀ i, r ≤ i → i < d → ∀ col, col < m+d-1 → shifted ops m a i col = ops.zero) ∧
    (∀ coeff : Nat → K, (∀ col, col < m+d-1 →
      sum ops (fun k => ops.mul (coeff k) (shifted ops m a k col)) d = ops.zero) →
      ∀ i, i < r → coeff i = ops.zero) := by
  constructor
  · intro i hir hid col _
    exact shifted_zero_row ops m i col a (htail i hir hid)
  · intro coeff hrel
    exact independent_active_rows ops m d r j a coeff hj hr hbefore hpivot htail hrel

-- In fact the entire relation kernel is precisely the unrestricted
-- coefficient space on the zero rows, expressed without a dimension
-- or matrix-rank API.
theorem shifted_window_kernel_iff (ops : Ops K) (m d r j : Nat)
    (a : Nat → Nat → K) (coeff : Nat → K)
    (hj : j < m) (hr : r ≤ d)
    (hbefore : ∀ i, i < r → ∀ l, l < j → a i l = ops.zero)
    (hpivot : ∀ i, i < r → a i j ≠ ops.zero)
    (htail : ∀ i, r ≤ i → i < d → ∀ l, l < m → a i l = ops.zero) :
    (∀ col, col < m+d-1 →
      sum ops (fun k => ops.mul (coeff k) (shifted ops m a k col)) d = ops.zero)
      ↔ (∀ i, i < r → coeff i = ops.zero) := by
  constructor
  · exact independent_active_rows ops m d r j a coeff hj hr hbefore hpivot htail
  · intro hcoeff col _
    apply sum_zero
    intro k hk
    by_cases hkr : k < r
    · rw [hcoeff k hkr, ops.zero_mul]
    · rw [shifted_zero_row ops m k col a (htail k (by omega) hk), ops.mul_zero]

#print axioms sum_zero
#print axioms sum_single
#print axioms shifted_pivot
#print axioms shifted_later_zero
#print axioms shifted_zero_row
#print axioms pivot_in_window
#print axioms independent_active_rows
#print axioms shifted_window
#print axioms shifted_window_kernel_iff

end ShiftWindow
