import Std

/-! The upper-bound arithmetic for the fixed OLS3 tensor. Indices are in
original manuscript order. No external solver or axiomatized conjectures. -/
namespace OLS3Upper

inductive I where | x | y | z deriving DecidableEq, Repr
open I

def index : I → Nat | x => 0 | y => 1 | z => 2
def negIndex : I → I | x => x | y => z | z => y
def target (a i j l : I) : Int :=
  if index j = (index a + index i) % 3 ∧ index l = (index a + 2*index i) % 3 then 1 else 0

abbrev Vec (R : Type) := I → R
def delta {R : Type} [OfNat R 0] [OfNat R 1] (h i : I) : R := if h = i then 1 else 0

def cyc {R : Type} [Mul R] [Add R] (p u r : Vec R) (i j k : I) : R :=
  p i*u j*r k + p j*u k*r i + p k*u i*r j

section
variable {R : Type} [Lean.Grind.CommRing R]
def u (i : I) : R := delta z i + delta x i
def v (i : I) : R := delta y i + u i
def p (Q : R) (i : I) : R := delta x i - Q*v i
def r (Q : R) (i : I) : R := delta y i - Q*delta z i
def s (Q : R) (i : I) : R := delta x i + Q*delta z i

def F (Q : R) (i j k : I) : R := cyc (p Q) u (r Q) i j k + Q*v i*v j*v k
def H (Q : R) (i j k : I) : R := (1+Q)*cyc (s Q) (s Q) (delta y) i j k +
  Q*Q*delta y i*delta y j*delta y k
def coeff (Q : R) (a i j l : I) : R :=
  let k := negIndex l
  match a with
  | x => F Q i j k
  | y => H Q i j k - Q*F Q i j k
  | z => Q*(F Q i j k - H Q i j k)

def cube (w : Vec R) (i j k : I) := w i*w j*w k
def w (Q b : R) (i : I) : R := s Q i + b*delta y i

theorem polarize (Q b t S₁ S₂ S₃ Y₁ Y₂ Y₃ : R)
    (h1 : 2*t*b = 1+Q) (h2 : (1+Q)*b*b = Q*Q) :
    t*((S₁+b*Y₁)*(S₂+b*Y₂)*(S₃+b*Y₃) -
       (S₁-b*Y₁)*(S₂-b*Y₂)*(S₃-b*Y₃)) =
    (1+Q)*(S₁*S₂*Y₃ + S₂*S₃*Y₁ + S₃*S₁*Y₂) + Q*Q*Y₁*Y₂*Y₃ := by
  calc
    _ = (2*t*b)*(S₁*S₂*Y₃ + S₂*S₃*Y₁ + S₃*S₁*Y₂) +
        ((2*t*b)*b*b)*Y₁*Y₂*Y₃ := by grind only
    _ = _ := by rw [h1, h2]

theorem hCubes (Q b t : R) (h1 : 2*t*b = 1+Q) (h2 : (1+Q)*b*b = Q*Q)
    (i j k : I) : H Q i j k = t*(cube (w Q b) i j k - cube (w Q (-b)) i j k) := by
  have hh := polarize Q b t (s Q i) (s Q j) (s Q k) (delta y i) (delta y j) (delta y k) h1 h2
  unfold H cyc cube w
  grind only

abbrev Term (R : Type) := Vec R × Vec R × Vec R × Vec R
def eval (term : Term R) (a i j l : I) : R :=
  term.1 a * term.2.1 i * term.2.2.1 j * term.2.2.2 l
def hasSix (X : I → I → I → I → R) : Prop :=
  ∃ t₁ t₂ t₃ t₄ t₅ t₆ : Term R, ∀ a i j l,
    X a i j l = eval t₁ a i j l + eval t₂ a i j l + eval t₃ a i j l +
                eval t₄ a i j l + eval t₅ a i j l + eval t₆ a i j l
def dF (Q : R) : Vec R | x => 1 | y => -Q | z => Q
def dH (Q : R) : Vec R | x => 0 | y => 1 | z => -Q

theorem sixPure (Q b t : R) (h1 : 2*t*b = 1+Q) (h2 : (1+Q)*b*b = Q*Q) :
    hasSix (coeff Q) := by
  refine ⟨(dF Q, p Q, u, fun l => r Q (negIndex l)),
          (dF Q, u, r Q, fun l => p Q (negIndex l)),
          (dF Q, r Q, p Q, fun l => u (negIndex l)),
          ((fun a => Q*dF Q a), v, v, fun l => v (negIndex l)),
          ((fun a => t*dH Q a), w Q b, w Q b, fun l => w Q b (negIndex l)),
          ((fun a => -t*dH Q a), w Q (-b), w Q (-b), fun l => w Q (-b) (negIndex l)), ?_⟩
  intro a i j l
  have h := hCubes Q b t h1 h2 i j (negIndex l)
  unfold cube at h
  cases a <;> simp only [coeff, eval, dF, dH]
  all_goals try rw [h]
  all_goals unfold F cyc
  all_goals grind only
/-- It is enough to choose a square root of 1+Q and the indicated inverses.
This states the field-side instantiation without any division tactic. -/
theorem sixFromSqrt (Q c ci qi half : R)
    (hc : c*c = 1+Q) (hci : c*ci=1) (hqi : Q*qi=1) (hhalf : 2*half=1) :
    hasSix (coeff Q) := by
  apply sixPure Q (Q*ci) ((1+Q)*c*qi*half)
  · calc
      _ = (1+Q)*(c*ci)*(Q*qi)*(2*half) := by grind only
      _ = _ := by rw [hci,hqi,hhalf]; grind only
  · calc
      _ = (Q*Q)*(c*ci)*(c*ci) := by rw [← hc]; grind only
      _ = _ := by rw [hci]; grind only
end

def residual (a i j l : I) : Int := coeff 0 a i j l

def sum3 (f : I → Int) := f x + f y + f z

theorem residualEnergy :
    sum3 (fun a => sum3 (fun i => sum3 (fun j => sum3 (fun l => (residual a i j l)^2)))) = 9 := by decide

/-- Explicit integer correction. Its entries are polynomials in Q. -/
def correction (Q : Int) : I → I → I → I → Int
  | x, x, x, y => 1
  | x, x, z, x => 1
  | x, x, z, y => 2
  | x, x, z, z => 1
  | x, y, x, y => 1
  | x, y, z, y => 1
  | x, z, x, x => 1
  | x, z, x, y => 2
  | x, z, y, x => 1
  | x, z, y, y => 1
  | x, z, z, x => 2
  | x, z, z, y => 3
  | x, z, z, z => 1
  | y, x, x, x => -1
  | y, x, x, y => -Q
  | y, x, y, y => 1
  | y, x, z, x => -Q
  | y, x, z, y => -2*Q
  | y, x, z, z => 1 - Q
  | y, y, x, y => 1 - Q
  | y, y, z, x => 1
  | y, y, z, y => 1
  | y, z, x, x => -Q
  | y, z, x, y => -2*Q
  | y, z, x, z => 1
  | y, z, y, x => 1 - Q
  | y, z, y, y => 1
  | y, z, z, x => -2*Q
  | y, z, z, y => -3*Q - 1
  | y, z, z, z => 1
  | z, x, x, x => 1
  | z, x, x, y => Q
  | z, x, x, z => -1
  | z, x, y, x => -1
  | z, x, y, y => -Q - 1
  | z, x, z, x => Q
  | z, x, z, y => 2*Q
  | z, x, z, z => -1
  | z, y, x, x => -1
  | z, y, x, y => -1
  | z, y, y, z => 1 - Q
  | z, y, z, x => -Q - 1
  | z, y, z, y => -Q^2
  | z, z, x, x => Q
  | z, z, x, y => 2*Q
  | z, z, x, z => -Q - 1
  | z, z, y, x => -1
  | z, z, y, y => -Q^2
  | z, z, z, x => 2*Q
  | z, z, z, y => 3*Q + 1
  | z, z, z, z => -Q^2
  | _, _, _, _ => 0

theorem grid (Q : Int) (a i j l : I) :
    coeff Q a i j l = residual a i j l + Q*target a i j l + Q*Q*correction Q a i j l := by
  cases a <;> cases i <;> cases j <;> cases l <;>
    simp [residual, coeff, F, H, cyc, p, u, r, v, s, delta, negIndex,
      target, index, correction] <;> grind only

#print axioms grid
#print axioms sixPure
#print axioms sixFromSqrt
#print axioms residualEnergy
end OLS3Upper
