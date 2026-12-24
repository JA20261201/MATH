import CHBase

/-!
# A forced large separation at a vertex attaining the adjusted average

If the two sides of the first cut cover at most five sevenths of its
part, the two global counts force many witnesses in the second part.
This would violate the incidence inequality. The estimate allows a
second cut covering up to 47/70 of the second part.
-/

namespace CH.Remainder

theorem expanding_arithmetic {m n r s T K loss b d e x y : ℕ}
    (hm : m = 3*r+1) (hn : n = 3*s+2) (large : 350 ≤ n)
    (ratio : m ≤ 2*n+9 ∧ n ≤ 2*m+3)
    (budget : 64*T ≤ 80*m+65*n)
    (left : 4*(m+n)+3*loss ≤ 3*(T+K)) (right : 2*m+5*n ≤ 3*(T+x))
    (avg : T+3*e ≤ 3*(x+y+1)) (cut : 70*(d+y) ≤ 47*n)
    (total : r+s+2 ≤ b+d+e) (small : e ≤ 2)
    (rev : s*b ≤ (n-y)*(r+1)) (hit : K ≤ y) (step : 0 < x → m < 2*b → 7*m < 10*(b+x) → 7*x ≤ m) :
    7*(b+x) > 5*m ∧ 4*b > m ∧ 0 < x := by
  refine ⟨?_,by omega,by omega⟩
  by_contra! bad
  have cap : 7*70*T ≤ 8*70*m+7*71*n := by omega
  have many : 110*m ≤ 210*b+4*n+210 := by omega
  have few : 210*(n-y)+40*m ≤ 143*n := by omega
  have size : 19*n ≤ 20*m+30 := by omega
  have wide : m < 2*b := by omega
  have le : n ≤ m := by
    by_cases high : 7*m < 10*(b+x)
    · have := step (by omega) wide high
      omega
    omega
  have gap : 210*(n-y) ≤ 103*n := by omega
  have flow : 3*s*b ≤ (n-y)*(m+2) := by
    rw [show m+2=3*(r+1) by omega]
    linarith only [rev]
  linarith only [Nat.mul_le_mul_left (3*s) wide, Nat.mul_le_mul_right (m+2) gap,
    congrArg (· * m) hn,flow,Nat.mul_le_mul_left m large,le,large]

end CH.Remainder
#print axioms CH.Remainder.expanding_arithmetic
