import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exp

namespace NilSmithLoss

/-- Algebraic combination of the two group bounds, conditional on their
mathematical proof. This does not formalize the finite-group arguments. -/
theorem combine_group_bounds
    {L G c x a2 alpha t k : ℝ}
    (hk : 0 ≤ k) (hkt : k*t = 2*alpha)
    (h1 : L ≤ G + c*x - 2*alpha*a2)
    (h2 : L ≤ G + t*a2) :
    (1+k)*L ≤ c*x + (1+k)*G := by
  have h2k := mul_le_mul_of_nonneg_left h2 hk
  have hc : k*t*a2 = 2*alpha*a2 := by rw [hkt]
  nlinarith [h1, h2k, hc]

/-- Division-free algebraic core of the strengthened saturation theorem.
Set u=1+2*b*alpha/q, H=h-a, G=b*J-ell.
The sufficient condition hs is equation (6) multiplied by b*d^2.
This is a conditional scalar lemma, not a formalization of Smith/lattice facts. -/
theorem charged_saturation
    {b d q u H R c x J ell E0 : ℝ}
    (hb : 0 < b) (hq : 0 < q) (hu : 0 < u)
    (hx : 0 ≤ x)
    (hc : c ≤ b*u)
    (henergy : x+E0 ≤ R)
    (hgroup : u*(q*H) ≤ c*x + u*(b*J-ell))
    (hs : b*d^2*(J-E0) ≤ (q-b*d^2)*R + d^2*ell) :
    d^2*H ≤ R := by
  have hcx := mul_le_mul_of_nonneg_right hc hx
  have h2 : u*(q*H) ≤ u*(b*(x+J)-ell) := by
    nlinarith [hgroup, hcx]
  have h3 : q*H ≤ b*(x+J)-ell := le_of_mul_le_mul_left h2 hu
  have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg d)
  have h5 := mul_le_mul_of_nonneg_left henergy (mul_nonneg hb.le (sq_nonneg d))
  have h6 : q*(d^2*H) ≤ q*R := by
    nlinarith [h4, h5, hs]
  exact le_of_mul_le_mul_left h6 hq

#print axioms combine_group_bounds
#print axioms charged_saturation

end NilSmithLoss
