import CHBase

/-!
# The local weighted inequality for defects one and five

Use the quarter bound on the tight side, the cut on the other side
and an incidence count between the two parts. The latter count gives
a quadratic obstruction after eliminating the two degrees. The small
orders 5, 8 and 11 are handled separately.
-/

namespace CH

private theorem square_bound (m k : ℕ) : 2*k*m ≤ m*m+k*k := by
  rcases le_total m k with h|h
  · have e := Nat.sub_add_cancel h
    linarith only [congrArg (m * ·) e,congrArg (k * ·) e,Nat.mul_le_mul_right (k-m) h]
  have e := Nat.sub_add_cancel h
  linarith only [congrArg (m * ·) e,congrArg (k * ·) e,Nat.mul_le_mul_right (m-k) h]

private theorem quadratic_five {m n d x y k : ℕ}
    (lb : m+28*n ≤ 36*d+24*y) (ub : 36*(m-x)+16*n ≤ 20*m+24*y+36)
    (prod : (m+2)*d ≤ (m-x)*k) :
    (m+2)*(m+28*n) + 16*n*k ≤ 24*(m+2)*y + (20*m+24*y+36)*k := by
  linarith only [Nat.mul_le_mul_left (m+2) lb,Nat.mul_le_mul_right k ub,prod]

set_option maxHeartbeats 2000000 in
theorem five_arithmetic {m n r s b d e x y i : ℕ}
    (hm : m = 3*r+1) (hn : n = 3*s+5)
    (pair : e+i ≤ 2) (total : r+s+3 ≤ b+d+e) (ox : b+x ≤ m) (oy : d+y ≤ n)
    (cap : 15*(x+y+i)+3 ≤ 7*(m+n))
    (cx : 0 < d → x ≤ 2*r)
    (ex : 0 < b → 0 < x → 4*(b+x) ≤ 3*m)
    (cuty : d+y ≤ 2*s+6 ∨ 2*d+y ≤ n ∨ d+2*y ≤ n)
    (mix : (r+1)*d ≤ (m-x)*(s+5)) (mix1 : s=1 → (r+1)*d ≤ (m-x)*5) :
    18*x+12*y+9*i < 8*(m+n)+9*e := by
  by_contra! bad
  have quarter : 4*(b+x) ≤ 3*m := by
    by_cases h : b = 0
    · have := cx (by omega)
      omega
    exact ex (by omega) (by omega)
  have lb : m+28*n ≤ 36*d+24*y := by omega
  have ub : 36*(m-x)+16*n ≤ 20*m+24*y+36 := by omega
  have key : m+2 = 3*(r+1) := by omega
  have prod : (m+2)*d ≤ (m-x)*(n+10) := by
    rw [key,show n+10 = 3*(s+5) by omega]
    linarith only [mix]
  have quad := quadratic_five lb ub prod
  by_cases big : 14 ≤ n
  · have bound : m+48*y ≤ 8*n := by rcases cuty with h|h|h <;> omega
    linarith only [quad,Nat.mul_le_mul_left (m+n+12) bound,
      Nat.mul_le_mul_left m big,Nat.mul_le_mul_left n big,big,square_bound m 43]
  have small : n = 5 ∨ n = 8 ∨ n = 11 := by omega
  rcases small with h|h|h
  · omega
  · have p : (m+2)*d ≤ (m-x)*15 := by
      rw [key]
      linarith only [mix1 (by omega)]
    have u := quadratic_five lb ub p
    rw [h] at u
    have cases : y = 0 ∨ (y = 1 ∧ m ≤ 16) := by omega
    rcases cases with c|⟨c,a⟩
    · rw [c] at u
      linarith only [u,square_bound m 37]
    rw [c] at u
    linarith only [u,square_bound m 16,a]
  have z : y = 0 := by omega
  rw [h,z] at quad
  linarith only [quad,square_bound m 55]

end CH
#print axioms CH.five_arithmetic
