import CHSingleArithmetic

/-!
# The sharper comparison with a three-vertex remainder

When the total order is divisible by three and both defects are at least
two, counting in one of the two directions costs more than five quarters
of the order of the two large parts together.
-/

namespace CH.Remainder

variable {m n r s q A B U W : ℕ}

set_option maxHeartbeats 1800000 in
private theorem dense_linear (hr : 3*r+2 ≤ m) (hs : 3*s+2 ≤ n)
    (deg : m+n+3 = 3*q)
    (ea : A+4*n+15 = 12*(q-r)) (eb : B+4*m+15 = 12*(q-s))
    (u : U = allowance m r s q 3) (w : W = allowance n s r q 3)
    (high : A+4*m+12*q ≤ 12*U+15) (pos : 4*n+12*q < 12*W+15) :
    12*U+12*W+30 ≤ 4*m+4*n+24*q+A+B ∧ 12*W+15 < 4*n+12*q+A ∧
    (m = n → 12*U+12*W+30 < 4*m+4*n+24*q+A+B) := by
  unfold allowance at u w
  omega

theorem dense_compare (ord : n ≤ m) (hr : 3*r+2 ≤ m) (hs : 3*s+2 ≤ n)
    (deg : m+n+3 = 3*q) :
    12*(n*allowance m r s q 3)+15*(m+n) < 12*(m*(q-r)+n*q) ∨
    12*(m*allowance n s r q 3)+15*(m+n) < 12*(n*(q-s)+m*q) := by
  let A := 12*(q-r)-4*n-15
  let B := 12*(q-s)-4*m-15
  have ea : A+4*n+15 = 12*(q-r) := by unfold A; omega
  have eb : B+4*m+15 = 12*(q-s) := by unfold B; omega
  have ma := congrArg (m * ·) ea
  have nb := congrArg (n * ·) eb
  by_contra! bad
  have high : A+4*m+12*q ≤ 12*allowance m r s q 3 + 15 := by
    by_contra! small
    linarith only [ma,bad.1,Nat.mul_lt_mul_of_pos_left small (show 0 < n by omega),
      Nat.mul_le_mul_right A ord]
  have pos : 4*n+12*q < 12*allowance n s r q 3 + 15 := by
    by_contra! small
    linarith only [nb,bad.2,Nat.mul_le_mul_left m small,
      Nat.mul_pos (show 0 < n by omega) (show 0 < B by omega)]
  obtain ⟨both,right,equal⟩ := dense_linear hr hs deg ea eb rfl rfl high pos
  by_cases eq : m = n
  · subst m
    linarith only [ma,nb,bad.1,bad.2,
      Nat.mul_lt_mul_of_pos_left (equal rfl) (show 0 < n by omega)]
  have diff := Nat.sub_add_cancel ord
  linarith only [ma,nb,bad.1,bad.2,Nat.mul_le_mul_left n both,
    Nat.mul_lt_mul_of_pos_left right (show 0 < m-n by omega),
    congrArg (· * (12*allowance n s r q 3+15)) diff,congrArg (· * (4*n+12*q+A)) diff]

end CH.Remainder
#print axioms CH.Remainder.dense_compare
