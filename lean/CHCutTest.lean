import CHBase

/-!
# Arithmetic data of two cuts

The variables r and s are internal degrees, a and c are fiber degrees.
T counts arcs from the interiors to the three extra vertices.
-/

namespace CH.Remainder

def CutRow (r s a c T e b d x y : ℕ) : Prop :=
  let m := 3*r+1
  let n := 3*s+2
  let U := 2*r+1+a
  let V := 2*s+2+c
  e ≤ 2 ∧ r+s+2 ≤ b+d+e ∧ b+x ≤ m ∧ d+y ≤ n ∧
  4*(m+n) ≤ 3*(T+y) ∧ 2*m+5*n ≤ 3*(T+x) ∧
  s*b ≤ (n-y)*(r+1) ∧ r*d ≤ (m-x)*(s+2) ∧
  (0 < b → y+s ≤ n) ∧ (0 < d → x+r ≤ m) ∧
  (0 < b → 0 < x → b+x ≤ U ∧ (b+x = U → 3*a+1 ∣ b)) ∧
  (0 < d → 0 < y → d+y ≤ V ∧ (d+y = V → 3*c+2 ∣ d)) ∧
  (s = 4*c+2 → 2 ≤ c → r ≤ b → 0 < d → 11*n < 16*(d+y) →
    3*(T+(3*c+2)) < 4*(m+n) → s+(3*c+2)+y ≤ n)

def CutTest (r s a c : ℕ) : Prop :=
  ∃ T : ℕ, T+(3*r+1)+(3*s+2) ≤ 3*((2*r+1+a)+(2*s+2+c)) ∧
    (¬ 5 ∣ 3*s+2 → 2*(3*r+1)+5*(3*s+2) ≤ 3*T) ∧
    (∃ b d x y, CutRow r s a c T 0 b d x y) ∧
    (∃ e b d x y, CutRow r s a c T e b d x y ∧ T+3*e ≤ 3*(x+y+1))

end CH.Remainder

/-- The sink and the adjusted-average vertex need not be distinct. -/
theorem CH.Remainder.CutTest.sink {r s a c : ℕ} (h : CH.Remainder.CutTest r s a c) :
    ∃ T b d x y, CH.Remainder.CutRow r s a c T 0 b d x y := by
  obtain ⟨T,_,_,p,_⟩ := h
  exact ⟨T,p⟩

#print axioms CH.Remainder.CutTest.sink
