import Std

namespace OptimalSlack

/-- Rearrange the deficit slack inequality without subtracting
from natural numbers prematurely. -/
theorem slack_general (b q n K r A : Nat)
    (h : n*K+A+b*A*q≤b*r*q*(q+1)) :
    (b*q+1)*A≤b*r*q*(q+1)-n*K := by
  have he : (b*q+1)*A=b*A*q+A := by
    rw [Nat.add_mul,Nat.one_mul]
    simp [Nat.mul_comm,Nat.mul_left_comm]
  rw [he]
  omega

/-- Equivalent conclusion from the original truncated-subtraction
form, provided the subtracted quantity is genuinely bounded. -/
theorem slack_general_sub (b q n K r A : Nat)
    (hn : 0<n) (hK : 0<K)
    (h : n*K+A≤b*(r*q*(q+1)-A*q)) :
    (b*q+1)*A≤b*r*q*(q+1)-n*K := by
  have Hpos : 0<n*K := Nat.mul_pos hn hK
  have Hq : A*q≤r*q*(q+1) := by
    by_cases he : A*q≤r*q*(q+1)
    · exact he
    · have hz : r*q*(q+1)-A*q=0 := by omega
      rw [hz,Nat.mul_zero] at h
      omega
  have HE : (r*q*(q+1)-A*q)+A*q=r*q*(q+1) := by omega
  have HM := congrArg (fun t=>b*t) HE
  rw [Nat.mul_add] at HM
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc] at HM
  apply slack_general
  omega

/-- At c=1 the entire coefficient is n, recovering the sharp
natural-number form of the claimed signed inequality. -/
theorem slack_c1 (b q n K r A : Nat) (hn : n=b*q+1)
    (h : n*K+A+b*A*q≤b*r*q*(q+1)) :
    n*K+n*A≤b*r*q*(q+1) := by
  have H := slack_general b q n K r A h
  rw [← hn] at H
  omega

/-- The movement inequality bounds q times the slack by K using
the actual parameter identities. -/
theorem slack_le_K (a b q c n m K r A : Nat)
    (hr : r=a*b) (hn : n=b*q+c) (hc : 1≤c)
    (_hq : 2≤q) (hKa : K+a=a*n+1)
    (hA : A+m=2*q*r)
    (hmove : K+a*n+1≤m+r) : q*A≤K := by
  have HAN : a*n=q*r+a*c := by
    rw [hn,hr,Nat.mul_add]
    simp [Nat.mul_comm,Nat.mul_left_comm]
  have HC : a≤a*c := by
    have H := Nat.mul_le_mul_left a hc
    simpa using H
  have HE : 2*q*r=q*r+q*r := by
    rw [Nat.mul_assoc]
    omega
  have HA : A≤r := by omega
  have HK : q*r≤K := by omega
  exact Nat.le_trans (Nat.mul_le_mul_left q HA) HK

#print axioms OptimalSlack.slack_general
#print axioms OptimalSlack.slack_general_sub
#print axioms OptimalSlack.slack_c1
#print axioms OptimalSlack.slack_le_K
end OptimalSlack
