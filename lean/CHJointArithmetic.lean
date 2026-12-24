import CHBase

/-!
# Combining bounds for the two interior parts

Positive incoming counts allow direct addition of the local cut bounds.
With just one positive count, a large total would force too many arcs
between the two interiors through the incidence inequality.
-/

namespace CH.Remainder

theorem joint_point {m n r s b d e x y i M N : ℕ}
    (hm : m = 3*r+1) (hn : n = 3*s+2) (large : 4 ≤ m) (large' : 8 ≤ n)
    (ratio : 3*m < 7*n+34 ∧ 3*n < 7*m+11)
    (pair : e+i ≤ 2) (total : r+s+2 ≤ b+d+e) (ox : b+x ≤ m) (oy : d+y ≤ n)
    (cx : 0 < d → x ≤ 2*r+1) (cy : 0 < b → y ≤ 2*s+2)
    (ex : 0 < b → 0 < x → 16*(b+x) ≤ M)
    (ey : 0 < d → 0 < y → 16*(d+y) ≤ N)
    (mix : r*d ≤ (m-x)*(s+2)) (rev : s*b ≤ (n-y)*(r+1))
    (mx : 16*(2*r+1) ≤ M) (ny : 16*(2*s+2) ≤ N) :
    48*(x+y)+24*i+16*(m+n) ≤ 3*(M+N)+24*e := by
  have left (p : 0 < x) : 16*(b+x) ≤ M := by
    by_cases h : 0 < b
    · exact ex h p
    have := cx (by omega)
    omega
  have right (p : 0 < y) : 16*(d+y) ≤ N := by
    by_cases h : 0 < d
    · exact ey h p
    have := cy (by omega)
    omega
  by_contra! bad
  by_cases h : 0 < x
  · have := left h
    by_cases k : 0 < y
    · have := right k
      omega
    have lo : 2*s+3 ≤ d := by omega
    have hi : m-x+s+1 ≤ 2*r := by omega
    have sq : r < (s+1)*(s+2) := by
      have lin : 3*r < 7*s+15 := by omega
      have bs : 2 ≤ s := by omega
      linarith only [lin,bs,Nat.mul_le_mul_left s bs]
    linarith only [mix,Nat.mul_le_mul_left r lo,Nat.mul_le_mul_right (s+2) hi,sq]
  have := right (by omega)
  have lo : 2*(r+1) ≤ b := by omega
  have hi : n-y < 2*s := by
    have rp : 0 < r := by clear ox; omega
    omega
  linarith only [rev,Nat.mul_le_mul_left s lo,
    Nat.mul_lt_mul_of_pos_right hi (Nat.succ_pos r)]

end CH.Remainder
#print axioms CH.Remainder.joint_point
