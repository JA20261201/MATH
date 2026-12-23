import CHParts

/-!
# The two possible directions of the cut count

Shift the cut allowance by q before taking a maximum to avoid signed
division. Comparing the two bounds uses only linear inequalities and
one product of nonnegative differences.
-/
namespace CH
namespace Remainder

def allowance (m r s q t : ℕ) : ℕ :=
  max ((4*m+3*s-6*r-1)/3) (max (m+2*s+t-q) ((m+s+q)/2))

theorem cap {m r s q t : ℕ} (b c e : ℕ) (he : e ≤ t) (d : q ≤ s+b+e)
    (cut : 3*(b+c)+6*r < 4*m ∨ 2*b+c ≤ m ∨ b+2*c ≤ m) :
    c+q ≤ allowance m r s q t + e := by
  unfold allowance
  omega

/-- The first case has no restriction on either transitive interior.
Only the third case needs extra conditions. -/
def Range (m n r s q t : ℕ) : Prop :=
  t = 1 ∨ t = 2 ∨
    (t = 3 ∧ (m+n+5 ≤ 3*q ∨ (m+n+4 ≤ 3*q ∧ 3*r+2 ≤ m ∧ 3*s+2 ≤ n) ∨
      (m % 3 = 0 ∧ n % 3 = 0)))

theorem Range.swap {m n r s q t : ℕ} (h : Range m n r s q t) : Range n m s r q t := by
  unfold Range at *
  omega

variable {m n r s q t A B U W : ℕ}

set_option maxHeartbeats 3500000 in
private theorem linear (hr : 3*r < m) (hs : 3*s < n)
    (deg : m+n+t ≤ 3*q) (cases : Range m n r s q t)
    (ea : A+2*n+3*t = 6*(q-r)) (eb : B+2*m+3*t = 6*(q-s))
    (u : U = allowance m r s q t) (w : W = allowance n s r q t)
    (high : A+2*m+6*q < 6*U+3*t) (pos : 2*n+6*q < 6*W+3*t) :
    6*U+6*W+6*t ≤ 2*m+2*n+12*q+A+B ∧ 6*W+3*t ≤ 2*n+6*q+A := by
  unfold allowance at u w
  unfold Range at cases
  rcases cases with h|h|⟨_,h|h|h⟩ <;> omega

/-- With m ≥ n, at least one of the two counts forces the sum of the
indegrees of the remainder to reach t times (m+n)/2. -/
theorem compare (ord : n ≤ m) (hr : 3*r < m) (hs : 3*s < n)
    (deg : m+n+t ≤ 3*q) (cases : Range m n r s q t) :
    2*(n*allowance m r s q t)+t*(m+n) ≤ 2*(m*(q-r)+n*q) ∨
    2*(m*allowance n s r q t)+t*(m+n) ≤ 2*(n*(q-s)+m*q) := by
  let A := 6*(q-r)-2*n-3*t
  let B := 6*(q-s)-2*m-3*t
  have ea : A+2*n+3*t = 6*(q-r) := by unfold A; unfold Range at cases; omega
  have eb : B+2*m+3*t = 6*(q-s) := by unfold B; unfold Range at cases; omega
  have ma := congrArg (m * ·) ea
  have nb := congrArg (n * ·) eb
  by_contra! bad
  have high : A+2*m+6*q < 6*allowance m r s q t+3*t := by
    by_contra! small
    linarith only [ma,bad.1,Nat.mul_le_mul_left n small,Nat.mul_le_mul_right A ord]
  have pos : 2*n+6*q < 6*allowance n s r q t+3*t := by
    by_contra! small
    linarith only [nb,bad.2,Nat.mul_le_mul_left m small,Nat.zero_le (n*B)]
  obtain ⟨both,right⟩ := linear hr hs deg cases ea eb rfl rfl high pos
  have eq := Nat.sub_add_cancel ord
  linarith only [ma,nb,bad.1,bad.2,Nat.mul_le_mul_left n both,
    Nat.mul_le_mul_left (m-n) right,congrArg (· * (6*allowance n s r q t+3*t)) eq,
    congrArg (· * (2*n+6*q+A)) eq]

end Remainder
end CH
#print axioms CH.Remainder.cap
#print axioms CH.Remainder.compare
