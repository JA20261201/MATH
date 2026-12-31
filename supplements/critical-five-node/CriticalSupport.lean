import Std

/-! Algebraic endpoints of the support, compatibility, grid and cubic
arguments. All hypotheses are displayed. No asymptotic result is assumed
to be kernel checked by these endpoints. -/
namespace Critical.Support

/-- A left unit and commuting left multiplications need a right unit
before one can interchange the arguments. The statement supplies both. -/
theorem commuteProduct {V : Type} (b : V → V → V) (one : V)
    (unit : ∀ f, b f one = f)
    (comm : ∀ f g z, b f (b g z) = b g (b f z)) :
    (∀ x y, b x y = b y x) ∧ (∀ x y z, b (b x y) z = b x (b y z)) := by
  have h : ∀ x y, b x y = b y x := by
    intro x y
    have u := comm x y one
    rw [unit,unit] at u
    exact u
  refine ⟨h, ?_⟩
  intro x y z
  rw [h (b x y) z, comm z x y, h z y]

/-- The long-block inverse exponents both fall short in the
excluded case. -/
theorem inverseExponents (m s : Nat) (hm : 2 ≤ m) (hs : 1 ≤ s) :
    m < m+s ∧ s+1 < m+s := by omega

theorem supportOptions (D k m s : Nat) (hD : D=m+1+s)
    (hk : 2 ≤ k) (hkD : k ≤ D) (hlo : k ≤ m+1) (hhi : m ≤ k)
    (hfast : m+s ≤ m ∨ m+s ≤ s+1) (hshort : m ≠ 1) :
    (k=D-1 ∨ k=D) ∧ m=D-1 ∧ s=0 := by omega

/-- A nonzero rank-one matrix slice in the span of normalized
multiplication slices gives a character after dividing by its value at 1. -/
theorem sliceCharacter {V K : Type} [Mul K] [OfNat K 1]
    (oneMul : ∀ u : K, 1*u = u)
    (b : V → V → V) (e : V) (unit : ∀ f, b e f = f)
    (sig ell : V → K) (hn : sig e=1)
    (inSpan : ∀ f g, sig f * sig g = ell (b f g)) :
    ∀ f g, sig f * sig g = sig (b f g) := by
  have h : ∀ f, sig f = ell f := by
    intro f
    have eq := inSpan e f
    rw [hn,oneMul,unit] at eq
    exact eq
  intro f g
  exact (inSpan f g).trans (h (b f g)).symm

/-- Exact incompatibility once the quadratic character value
exceeds the rescaled perturbation. -/
theorem characterGap {V K : Type} [Mul K] [LT K]
    (irrefl : ∀ a : K, ¬ a < a) (sig : V → K) (b : V → V → V)
    (x : V) (h : sig x * sig x = sig (b x x))
    (small : sig (b x x) < sig x * sig x) : False := by
  rw [h] at small
  exact irrefl _ small

/-- Scalar Hankel recurrence in the affine model, with signs chosen
for n²G + nU + V. -/
theorem forcedRecurrence (a b z u v w : Int)
    (step : -w + z*v + (b-a*z)*u = 0) :
    w = z*v - (a*z-b)*u := by grind

/-- Squared-moment and first-moment cancellation force an unordered
collision in the split four-dimensional example. -/
theorem momentCollision (a b c d : Int)
    (lin : a+b=c+d) (quad : a^2+b^2=c^2+d^2) :
    a=c ∨ a=d := by
  have e : b=c+d-a := by omega
  rw [e] at quad
  have h : (a-c)*(a-d)=0 := by grind
  by_cases hc : a=c
  · exact Or.inl hc
  · right
    by_cases hd : a=d
    · exact hd
    · exact False.elim (Int.mul_ne_zero (by omega) (by omega) h)

/-- Bounded integral measurements vanish once below one. -/
theorem integralRowZero (z : Int) (h : -1<z) (h' : z<1) : z=0 := by omega

#print axioms commuteProduct
#print axioms inverseExponents
#print axioms supportOptions
#print axioms sliceCharacter
#print axioms characterGap
#print axioms forcedRecurrence
#print axioms momentCollision
#print axioms integralRowZero
end Critical.Support
