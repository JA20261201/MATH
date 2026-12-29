import Std

/- Scalar and combinatorial certificates only, NOT a formalization of the tensor theorem. -/
namespace DeepPartialContact

/-- If h=j+1 overlap labels are covered by 2j+1 arcs, a nonempty
    rank-one interior rectangle must be a star. -/
theorem rectangle_is_star (j x y : Nat)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hX : x ≤ j+1) (hY : y ≤ j+1)
    (h : x*y+((j+1)-x)+((j+1)-y) ≤ 2*j+1) : x=1 ∨ y=1 := by
  cases x with
  | zero => omega
  | succ x =>
    cases y with
    | zero => omega
    | succ y =>
      have hxy : x*y = 0 := by
        simp only [Nat.succ_mul, Nat.mul_succ] at h
        omega
      cases Nat.mul_eq_zero.mp hxy with
      | inl h0 => left; omega
      | inr h0 => right; omega

/-- Elementary rank/count interface, with separate hypotheses for the spectral
    and contact inequalities; it does not purport to establish those hypotheses. -/
theorem count_dichotomy (j h t : Nat)
    (hj : j ≤ h) (hh : h+j ≤ t) (ht : t ≤ 2*j+1) :
    (h=j ∧ (t=2*j ∨ t=2*j+1)) ∨ (h=j+1 ∧ t=2*j+1) := by omega

/-- Required strict precision in ternary OLS3, not the endpoint. -/
theorem ols3_depth_iff (a b : Nat) : 9*a < 3*(a+b) ↔ 2*a < b := by omega

/-- Numeric end of the valuation obstruction, with divisibility premises external. -/
theorem impossible_valuation (j m a b v : Nat)
    (hlarge : m < j*(a+b)) (hlow : j*(a+b) ≤ v) (hup : v ≤ m) : False := by omega

#print axioms rectangle_is_star
#print axioms count_dichotomy
#print axioms ols3_depth_iff
#print axioms impossible_valuation
end DeepPartialContact
