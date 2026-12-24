import CHTwoArithmetic

/-!
# Weighted comparison for exceptional orders of very different sizes

The term involving incoming arcs from the smaller interior is given
the larger weight. Its incidence bound is used when the outdegree
toward the larger interior dominates the local separation.
-/

namespace CH.Remainder

variable {m n r s u v b d e x y i D : ℕ}

private theorem ratio_quadratic
    (pol : (u = 1 ∧ r ≥ 2*s+5 ∧ D = 4*m+4*n) ∨
           (u = 2 ∧ r ≥ 2*s+2 ∧ D = 5*m+2*n))
    (hm : m = 3*r+u) (hn : n = 3*s+v) (t : u+v=3)
    (bad : (r+u+s)*(14*D+63*(r+s+2)) + 105*s*(r+s+2) ≤
      (r+u+s)*(63*m+45*n+126) + 105*(r+u)*n + 75*s*n) : False := by
  rcases pol with ⟨eq,lo,dx⟩|⟨eq,lo,dx⟩
  · have vv : v = 2 := by omega
    rw [dx,hm,hn,eq,vv] at bad
    linarith only [bad, Nat.mul_le_mul_left r lo,Nat.mul_le_mul_left s lo,lo,Nat.zero_le s,
      Nat.zero_le (s*s)]
  have vv : v = 1 := by omega
  rw [dx,hm,hn,eq,vv] at bad
  linarith only [bad,Nat.mul_le_mul_left r lo,Nat.mul_le_mul_left s lo,lo,Nat.zero_le s,
    Nat.zero_le (s*s)]

private theorem ratio_mix
    (pol : (u = 1 ∧ r ≥ 2*s+5 ∧ D = 4*m+4*n) ∨
           (u = 2 ∧ r ≥ 2*s+2 ∧ D = 5*m+2*n))
    (hm : m = 3*r+u) (hn : n = 3*s+v) (t : u+v=3)
    (pair : e+i ≤ 2) (total : r+s+2 ≤ b+d+e) (oy : d+y ≤ n)
    (cut : b+2*x ≤ m) (qb : 7*(d+y) ≤ 5*n)
    (rev : s*b ≤ (n-y)*(r+u))
    (bad : 2*D+9*e ≤ 18*x+24*y+9*i) : False := by
  have lb : 14*D+63*(r+s+2) ≤ 63*m+45*n+105*y+63*i := by omega
  have up : 7*(r+s+2)+7*y ≤ 7*b+5*n+7*e := by omega
  have mix : 7*(r+u+s)*y + 7*s*(r+s+2) ≤ 7*(r+u)*n + 5*s*n + 7*s*e := by
    linarith only [Nat.mul_le_mul_left s up,rev,
      congrArg (· * (r+u)) (Nat.sub_add_cancel (show y ≤ n by omega))]
  refine ratio_quadratic pol hm hn t ?_
  have coef : 105*s ≤ 63*(r+u+s) := by rcases pol with hh|hh <;> omega
  linarith only [Nat.mul_le_mul_left (r+u+s) lb,mix,Nat.mul_le_mul_left (r+u+s) pair,
    Nat.mul_le_mul_right e coef]

set_option maxHeartbeats 2000000 in
theorem ratio_point
    (pol : (u = 1 ∧ r ≥ 2*s+5 ∧ D = 4*m+4*n) ∨
           (u = 2 ∧ r ≥ 2*s+2 ∧ D = 5*m+2*n))
    (hm : m = 3*r+u) (hn : n = 3*s+v) (t : u+v=3)
    (pair : e+i ≤ 2) (total : r+s+2 ≤ b+d+e) (ox : b+x ≤ m) (oy : d+y ≤ n)
    (cap : 15*(x+y+i)+3 ≤ 7*(m+n))
    (cx : 0 < d → x ≤ 2*r+u) (cy : 0 < b → y ≤ 2*s+v)
    (ex : 5*u ≤ m → 0 < b → 0 < x → 4*(b+x) ≤ 3*m)
    (ey : 5*v ≤ n ∨ n=8 → 0 < d → 0 < y → 4*(d+y) ≤ 3*n)
    (cutx : 3*(b+x)+6*r+1 < 4*m ∨ 2*b+x ≤ m ∨ b+2*x ≤ m)
    (cuty : 3*(d+y)+6*s+1 < 4*n ∨ 2*d+y ≤ n ∨ d+2*y ≤ n)
    (second : 2*n ≤ 7*s → 0 < d → 0 < y →
      7*(d+y) ≤ 5*n ∨ (4*d ≤ n ∧ 2*y ≤ n) ∨ (4*y ≤ n ∧ 2*d ≤ n))
    (mix : r*d ≤ (m-x)*(s+v)) (rev : s*b ≤ (n-y)*(r+u)) :
    18*x+24*y+9*i < 2*D+9*e := by
  have zero : 18*(x+y)+9*i < 8*(m+n)+9*e := by
    rcases pol with ⟨hu,lo,_⟩|⟨hu,lo,_⟩
    · have vv : v = 2 := by omega
      subst u v
      exact two_arithmetic_all hm hn cap pair total ox oy cx cy (ex (by omega))
        (fun h => ey (by omega)) (by omega) mix rev
    have vv : v = 1 := by omega
    subst u v
    have ey' : 0 < d → 0 < y → 4*(d+y) ≤ 3*n := by
      by_cases small : 5 ≤ n
      · exact ey (.inl (by omega))
      intro hd hy
      omega
    rw [Nat.add_comm x y,Nat.add_comm m n]
    exact two_arithmetic_all hn hm (by omega) pair (by omega) oy ox cy cx ey'
      (fun h => ex (by omega)) (by omega) rev mix
  by_contra! bad
  have mpos : 0 < b := by rcases pol with h|h <;> omega
  have yp : 0 < y := by rcases pol with h|h <;> omega
  have xp : 0 < x := by have := cy mpos; rcases pol with h|h <;> omega
  have xx := ex (by rcases pol with h|h <;> omega) mpos xp
  have yy := cy mpos
  have qb : 4*(d+y) ≤ 3*n := by
    by_cases lg : 5*v ≤ n ∨ n=8
    · by_cases pd : 0 < d
      · exact ey lg pd yp
      rcases pol with h|h <;> omega
    rcases pol with ⟨hu,lo,dg⟩|hh
    · have vv : v = 2 := by omega
      obtain hs : s=0 ∨ s=1 := by omega
      rcases hs with hs|hs
      · rcases cutx with hx|hx|hx
        · omega
        · omega
        by_cases ee : e=0
        · have : x < r := by omega
          omega
        omega
      have tip : y ≤ 3 ∨ b ≤ r+1 := by
        by_cases yg : y≤3
        · exact .inl yg
        rw [hs,show n-y=1 by omega,hu,one_mul,one_mul] at rev
        exact .inr rev
      rcases cutx with hx|hx|hx <;> omega
    omega
  clear cuty
  rcases cutx with h|h|h
  · rcases pol with h'|h' <;> omega
  · rcases pol with h'|h' <;> omega
  have q : 7*(d+y) ≤ 5*n := by
    by_cases big : 2*n ≤ 7*s
    · by_cases pd : 0 < d
      · have := second big pd yp
        rcases pol with hh|hh <;> omega
      rcases pol with hh|hh <;> omega
    have tip : s=0 ∨ y+s<n ∨ b≤r+u := by
      by_contra! bad'
      have z := Nat.mul_le_mul_right (r+u) (show n-y≤s by omega)
      exact (not_lt_of_ge (rev.trans z)) (Nat.mul_lt_mul_of_pos_left bad'.2.2 (by omega))
    obtain hs : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by rcases pol with hh|hh <;> omega
    rcases hs with hs|hs|hs|hs
    · rcases pol with hh|hh <;> omega
    · rcases pol with hh|hh <;> omega
    · rcases pol with hh|hh <;> omega
    by_cases zeroe : e = 0
    · by_cases hi : d ≤ 1
      · have : x+2 ≤ r := by rcases pol with hh|hh <;> omega
        rcases pol with hh|hh <;> omega
      rcases pol with hh|hh <;> omega
    rcases pol with hh|hh <;> omega
  exact ratio_mix pol hm hn t pair total oy h q rev bad

end CH.Remainder
#print axioms CH.Remainder.ratio_point
