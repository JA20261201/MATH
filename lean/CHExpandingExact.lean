import CHBase

/-!
# The exact cut bound for the second part

When the second part expands by its degree, both global counts have
a sharper form. For the four smallest possible orders of the first
part we retain the integral bound on the size of its separated pair.
-/

namespace CH.Remainder

theorem expanding_exact {m n r s T K b d e x y : ℕ}
    (hm : m = 3*r+1) (hn : n = 3*s+2) (large : 63 ≤ m+n) (div : 4 ∣ m)
    (ratio : m ≤ 2*n+9 ∧ n ≤ 2*m+3) (budget : 4*T ≤ 5*m+4*n+8)
    (left : 4*(m+n) ≤ 3*(T+K)) (right : 2*m+5*n ≤ 3*T)
    (avg : T+3*e ≤ 3*(x+y+1)) (cut : d+y ≤ 2*s+2)
    (total : r+s+2 ≤ b+d+e) (small : e ≤ 2)
    (rev : s*b ≤ (n-y)*(r+1)) (hit : K ≤ y) (ox : b+x ≤ m)
    (m52 : m=52 → b+x≤36) :
    7*(b+x)>5*m ∧ 4*b>m ∧ 0<x ∧ (16 ∣ m → s+2<K) := by
  refine ⟨?_,by omega,by omega,by omega⟩
  by_contra! bad
  by_cases big : 88 ≤ m
  · have size : 7*n ≤ 5*m+21 := by omega
    have many : 11*m ≤ 21*b+77 := by omega
    have few : 21*(n-y)+4*m ≤ 14*n+42 := by omega
    rw [hm,hn] at size few
    rw [hm] at many
    rw [hn] at rev
    have low : 29 ≤ r := by omega
    linarith only [Nat.mul_le_mul_left s many, Nat.mul_le_mul_right (r+1) few, rev,
      Nat.mul_le_mul_left r size, size,Nat.mul_le_mul_left r low, low]
  obtain h : m=40 ∨ m=52 ∨ m=64 ∨ m=76 := by omega
  rcases h with h|h|h|h
  · have lo := Nat.mul_le_mul_left s (show 19 ≤ b by omega)
    rw [show r=13 by omega] at rev
    omega
  · have lo := Nat.mul_le_mul_left s (show 27 ≤ b by omega)
    rw [show r=17 by omega] at rev
    omega
  · have lo := Nat.mul_le_mul_left s (show 32 ≤ b by omega)
    rw [show r=21 by omega] at rev
    omega
  have lo := Nat.mul_le_mul_left s (show 37 ≤ b by omega)
  rw [show r=25 by omega] at rev
  omega

end CH.Remainder
#print axioms CH.Remainder.expanding_exact
