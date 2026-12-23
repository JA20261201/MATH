import CHBase

/-!
# The local equal-weight inequality for defects one and two

Two positive incoming counts contradict the quarter bounds, allowing
rounding losses for the very small blocks. With only one incoming count,
a count of incidences gives a contradictory quadratic inequality.
-/

namespace CH

private theorem square_bound (m k : ℕ) : 2*k*m ≤ m*m+k*k := by
  rcases le_total m k with h|h
  · have e := Nat.sub_add_cancel h
    linarith only [congrArg (m * ·) e,congrArg (k * ·) e,Nat.mul_le_mul_right (k-m) h]
  have e := Nat.sub_add_cancel h
  linarith only [congrArg (m * ·) e,congrArg (k * ·) e,Nat.mul_le_mul_right (m-k) h]

set_option maxHeartbeats 1500000 in
private theorem two_core {m n r s b d e x y i : ℕ}
    (hm : m = 3*r+1) (hn : n = 3*s+2) (size : 37 ≤ m+n ∨ 15*(x+y+i)+3 ≤ 7*(m+n))
    (pair : e+i ≤ 2) (total : r+s+2 ≤ b+d+e) (ox : b+x ≤ m) (oy : d+y ≤ n)
    (cx : 0 < d → x ≤ 2*r+1) (cy : 0 < b → y ≤ 2*s+2)
    (ex : 0 < b → 0 < x → 4*(b+x) ≤ 3*m)
    (ey : 10 ≤ n → 0 < d → 0 < y → 4*(d+y) ≤ 3*n)
    (cuty : d+y ≤ 2*s+2 ∨ 2*d+y ≤ n ∨ d+2*y ≤ n)
    (mix : r*d ≤ (m-x)*(s+2)) (rev : s*b ≤ (n-y)*(r+1)) :
    18*(x+y)+9*i < 8*(m+n)+9*e := by
  by_contra! bad
  have slack : 9 ≤ m+n ∧ (32 ≤ m+n ∨ e+i = 0) ∧ (37 ≤ m+n ∨ e+i ≤ 1) := by
    rcases size with h|h <;> omega
  have left : 4 ≤ m → 0 < x → 4*(b+x) ≤ 3*m := by
    intro h a
    by_cases z : b = 0
    · have := cx (by omega)
      omega
    exact ex (by omega) a
  have right : 10 ≤ n → 0 < y → 4*(d+y) ≤ 3*n := by
    intro h a
    by_cases z : d = 0
    · have := cy (by omega)
      omega
    exact ey h (by omega) a
  by_cases z : x = 0
  · by_cases little : n < 10
    · have a : 0 < b := by
        by_contra! no
        omega
      have := cy a
      have eq : s = 1 ∧ r = 1 := by
        have cases : r = 0 ∨ r = 1 ∨ 2 ≤ r := by omega
        rcases cases with a|a|a <;> rcases size with h|h <;> omega
      rw [eq.1,eq.2] at rev
      omega
    have := right (by omega) (by omega)
    have lb : n+28*m ≤ 36*b := by omega
    have ub : 36*(n-y)+16*m ≤ 20*n+36 := by omega
    have p : 3*s*b ≤ (n-y)*(m+2) := by
      rw [show m+2 = 3*(r+1) by omega]
      linarith only [rev]
    have quad : n*n+8*m*n+16*m*m ≤ 42*n+60*m+72 := by
      linarith only [p,Nat.mul_le_mul_left (3*s) lb,Nat.mul_le_mul_right (m+2) ub,
        congrArg (· * n) hn,congrArg (· * m) hn]
    have big : 7 ≤ m := by omega
    linarith only [quad,Nat.mul_le_mul_left n big,Nat.mul_le_mul_left m big,big,Nat.zero_le (n*n)]
  by_cases w : y = 0
  · have := left (by omega) (by omega)
    have lb : m+28*n ≤ 36*d := by omega
    have ub : 36*(m-x)+16*n ≤ 20*m+36 := by omega
    have p : 3*r*d ≤ (m-x)*(n+4) := by
      rw [show n+4 = 3*(s+2) by omega]
      linarith only [mix]
    have quad : m*m+8*m*n+16*n*n ≤ 81*m+144 := by
      linarith only [p,Nat.mul_le_mul_left (3*r) lb,Nat.mul_le_mul_right (n+4) ub,
        congrArg (· * m) hm,congrArg (· * n) hm]
    by_cases small : n = 5
    · rw [small] at quad
      have big : 34 ≤ m := by omega
      linarith only [quad,big,square_bound m 34]
    have big : 8 ≤ n := by omega
    linarith only [quad,Nat.mul_le_mul_left m big,Nat.mul_le_mul_left n big,
      big,square_bound m 9,Nat.zero_le m]
  by_cases h : 4 ≤ m
  · have := left h (by omega)
    by_cases l : 10 ≤ n
    · have := right l (by omega)
      omega
    by_cases u : d = 0
    · have := cy (by omega)
      omega
    rcases cuty with c|c|c <;> omega
  by_cases u : n < 10
  · have : m = 1 := by omega
    by_cases v : d = 0
    · omega
    rcases cuty with c|c|c <;> omega
  have := right (by omega) (by omega)
  omega

theorem two_arithmetic {m n r s b d e x y i : ℕ}
    (hm : m = 3*r+1) (hn : n = 3*s+2) (size : 37 ≤ m+n)
    (pair : e+i ≤ 2) (total : r+s+2 ≤ b+d+e) (ox : b+x ≤ m) (oy : d+y ≤ n)
    (cx : 0 < d → x ≤ 2*r+1) (cy : 0 < b → y ≤ 2*s+2)
    (ex : 0 < b → 0 < x → 4*(b+x) ≤ 3*m)
    (ey : 10 ≤ n → 0 < d → 0 < y → 4*(d+y) ≤ 3*n)
    (cuty : d+y ≤ 2*s+2 ∨ 2*d+y ≤ n ∨ d+2*y ≤ n)
    (mix : r*d ≤ (m-x)*(s+2)) (rev : s*b ≤ (n-y)*(r+1)) :
    18*(x+y)+9*i < 8*(m+n)+9*e := by
  exact two_core hm hn (.inl size) pair total ox oy cx cy ex ey cuty mix rev

theorem two_arithmetic_all {m n r s b d e x y i : ℕ}
    (hm : m = 3*r+1) (hn : n = 3*s+2) (cap : 15*(x+y+i)+3 ≤ 7*(m+n))
    (pair : e+i ≤ 2) (total : r+s+2 ≤ b+d+e) (ox : b+x ≤ m) (oy : d+y ≤ n)
    (cx : 0 < d → x ≤ 2*r+1) (cy : 0 < b → y ≤ 2*s+2)
    (ex : 0 < b → 0 < x → 4*(b+x) ≤ 3*m)
    (ey : 10 ≤ n → 0 < d → 0 < y → 4*(d+y) ≤ 3*n)
    (cuty : d+y ≤ 2*s+2 ∨ 2*d+y ≤ n ∨ d+2*y ≤ n)
    (mix : r*d ≤ (m-x)*(s+2)) (rev : s*b ≤ (n-y)*(r+1)) :
    18*(x+y)+9*i < 8*(m+n)+9*e := by
  exact two_core hm hn (.inr cap) pair total ox oy cx cy ex ey cuty mix rev

end CH
#print axioms CH.two_arithmetic
#print axioms CH.two_arithmetic_all
