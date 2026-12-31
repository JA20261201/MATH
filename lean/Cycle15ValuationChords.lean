import Std

/-! Valuation-hinge profiles and exact secant gains for the two-exponent criterion.
The inputs are a finite list of (valuation, valuation, nonnegative weight)
triples. This file does not identify this list with the prime factors of N,
prove a logarithm identity, or assume a global matrix saturation theorem. -/
open Lean.Grind Std
namespace Cycle15.ValuationChords

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] [DecidableLE K]
open OrderedRing

def posPart (x : K) : K := if 0 ≤ x then x else 0
def hinge (n v x : K) : K := posPart (n-v*x)
def mix (u a b : K) : K := (1-u)*a+u*b

theorem posPart_nonneg (x : K) : 0 ≤ posPart x := by
  unfold posPart
  split <;> grind

theorem le_posPart (x : K) : x ≤ posPart x := by
  unfold posPart
  split <;> grind

/-- Secant minus curve, multiplied by b-a; no division or distinctness
of the endpoints is needed. -/
def defect (f : K → K) (a x b : K) : K :=
  (b-x)*f a + (x-a)*f b - (b-a)*f x

theorem hinge_defect_nonneg (n v a x b : K) (hl : a ≤ x) (hr : x ≤ b) :
    0 ≤ defect (hinge n v) a x b := by
  have ha := le_posPart (n-v*a)
  have hb := le_posPart (n-v*b)
  have h1 := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hr)
    (OrderedAdd.sub_nonneg_iff.mpr ha)
  have h2 := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hl)
    (OrderedAdd.sub_nonneg_iff.mpr hb)
  have h3 := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hr) (posPart_nonneg (n-v*a))
  have h4 := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hl) (posPart_nonneg (n-v*b))
  unfold defect hinge
  by_cases hx : 0 ≤ n-v*x
  · rw [show posPart (n-v*x) = n-v*x by simp [posPart, hx]]
    grind
  · rw [show posPart (n-v*x) = 0 by simp [posPart, hx]]
    grind

/-- Inside a crossing edge the exact secant defect is triangular in x.
Endpoints and a root exactly at x are allowed. -/
theorem crossing_defect (n v a x b : K) (ha : 0 ≤ n-v*a) (hb : n-v*b ≤ 0) :
    defect (hinge n v) a x b =
      if 0 ≤ n-v*x then (x-a)*(v*b-n) else (b-x)*(n-v*a) := by
  have za : posPart (n-v*a) = n-v*a := by simp [posPart, ha]
  have zb : posPart (n-v*b) = 0 := by
    unfold posPart
    split <;> grind
  unfold defect hinge
  rw [za, zb]
  by_cases hx : 0 ≤ n-v*x
  · simp only [posPart, ite_eq_left hx]
    grind
  · simp only [posPart, ite_eq_right hx]
    grind

/-- Nonnegative weight (for the intended application the weight is log of a prime).
The two valuation parameters are unrestricted; convexity does not need their signs. -/
structure Atom (K : Type) [LE K] [OfNat K 0] where
  n : K
  v : K
  w : K
  nonneg : 0 ≤ w

def profile : List (Atom K) → K → K
  | [], _ => 0
  | z::zs, x => z.w*hinge z.n z.v x + profile zs x

def defectSum : List (Atom K) → K → K → K → K
  | [], _, _, _ => 0
  | z::zs, a,x,b => z.w*defect (hinge z.n z.v) a x b + defectSum zs a x b

theorem profile_defect_eq (zs : List (Atom K)) (a x b : K) :
    defect (profile zs) a x b = defectSum zs a x b := by
  induction zs with
  | nil => simp [defect, profile, defectSum] <;> grind
  | cons z zs ih =>
    simp only [defect, profile, defectSum] at *
    grind

theorem profile_defect_nonneg (zs : List (Atom K)) (a x b : K)
    (hl : a ≤ x) (hr : x ≤ b) :
    0 ≤ defect (profile zs) a x b := by
  rw [profile_defect_eq]
  induction zs with
  | nil => simp [defectSum]
  | cons z zs ih =>
    have h := mul_nonneg z.nonneg (hinge_defect_nonneg z.n z.v a x b hl hr)
    simp only [defectSum]
    grind

theorem profile_midpoint (zs : List (Atom K)) (p : K) :
    2*profile zs (p+1) ≤ profile zs p + profile zs (p+2) := by
  have h := profile_defect_nonneg zs p (p+1) (p+2) (by grind) (by grind)
  unfold defect at h
  grind

/-- Exact weighted sum of the two *endpoint* secant defects, not merely
the secant defect at the interior interpolation point. -/
theorem chord_gap_exact (zs : List (Atom K)) (a j k b u : K) :
    (b-mix u j k)*profile zs a+(mix u j k-a)*profile zs b
       -(b-a)*mix u (profile zs j) (profile zs k) =
      mix u (defectSum zs a j b) (defectSum zs a k b) := by
  rw [← profile_defect_eq, ← profile_defect_eq]
  unfold defect mix
  grind

/-- Any enclosing chord dominates the inner chord at all interpolation
weights. In particular set k=j+1 for adjacent-exponent comparison. -/
theorem outer_chord_dominates (zs : List (Atom K)) (a j k b u : K)
    (hj : a ≤ j) (hj' : j ≤ b) (hk : a ≤ k) (hk' : k ≤ b)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (b-a)*mix u (profile zs j) (profile zs k) ≤
      (b-mix u j k)*profile zs a+(mix u j k-a)*profile zs b := by
  have h1 := mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr hu') (profile_defect_nonneg zs a j b hj hj')
  have h2 := mul_nonneg hu (profile_defect_nonneg zs a k b hk hk')
  have e := chord_gap_exact zs a j k b u
  rw [← profile_defect_eq, ← profile_defect_eq] at e
  unfold mix at e ⊢
  grind


/-- A decreasing valuation hinge has a strict secant defect at an interior
point exactly when it turns strictly between the outer endpoints. -/
theorem hinge_defect_pos_iff (n v a x b : K) (hv : 0 ≤ v)
    (hl : a < x) (hr : x < b) :
    0 < defect (hinge n v) a x b ↔ v*a < n ∧ n < v*b := by
  have hv1 := mul_nonneg hv (OrderedAdd.sub_nonneg_iff.mpr (Std.le_of_lt hl))
  have hv2 := mul_nonneg hv (OrderedAdd.sub_nonneg_iff.mpr (Std.le_of_lt hr))
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro hn
      have za : posPart (n-v*a) = 0 := by unfold posPart; split <;> grind
      have zx : posPart (n-v*x) = 0 := by unfold posPart; split <;> grind
      have zb : posPart (n-v*b) = 0 := by unfold posPart; split <;> grind
      unfold defect hinge at h
      rw [za, zx, zb] at h
      grind
    · apply Classical.byContradiction
      intro hn
      have za : 0 ≤ n-v*a := by grind
      have zx : 0 ≤ n-v*x := by grind
      have zb : 0 ≤ n-v*b := by grind
      simp only [defect, hinge, posPart, ite_eq_left za, ite_eq_left zx, ite_eq_left zb] at h
      grind
  · intro ⟨h1,h2⟩
    rw [crossing_defect n v a x b (by grind) (by grind)]
    split
    · exact mul_pos (OrderedAdd.sub_pos_iff.mpr hl) (OrderedAdd.sub_pos_iff.mpr h2)
    · exact mul_pos (OrderedAdd.sub_pos_iff.mpr hr) (OrderedAdd.sub_pos_iff.mpr h1)

/-- Constant plus single-kink profile. For N=d^j C with gcd(C,d)=1, the
arithmetic substitution is c=log C and w=log d. Only this algebraic implication
is asserted here. The equality is denominator-cleared. -/
theorem structured_gain (c w a j k b u : K) (ha : a ≤ j) (hb : j ≤ b) (hk : j ≤ k) :
    let f := fun x : K => c + w * posPart (j-x)
    (b-mix u j k)*f a + (mix u j k-a)*f b - (b-a)*mix u (f j) (f k) =
      (b-mix u j k)*(j-a)*w := by
  have za : posPart (j-a) = j-a := by unfold posPart; split <;> grind
  have zb : posPart (j-b) = 0 := by unfold posPart; split <;> grind
  have zk : posPart (j-k) = 0 := by unfold posPart; split <;> grind
  have zj : posPart (j-j) = 0 := by unfold posPart; split <;> grind
  dsimp only
  rw [za, zb, zj, zk]
  unfold mix
  grind

#print axioms hinge_defect_pos_iff
#print axioms structured_gain

#print axioms hinge_defect_nonneg
#print axioms crossing_defect
#print axioms profile_defect_eq
#print axioms profile_defect_nonneg
#print axioms profile_midpoint
#print axioms chord_gap_exact
#print axioms outer_chord_dominates

end Cycle15.ValuationChords

