import Std

/-!
Kernel-checked coefficient certificate for the upper-bound construction in
"The eventual matched two-error rank of the multiplication tensor of S₃".
No claim about the eventual lower bound is made here.

The coefficient ring is Z[W]/(W²+W+1). Its pair (a,b) denotes a+bW.
Indices 0,1,2 are rotation exponents, parity 0,1 is the power of a
transposition, and group elements are s^parity r^rotation.
We check the coefficients of a polynomial identity in an indeterminate Q;
each side is 3Q times the proposed approximant.
-/
namespace S3SixTerm

abbrev Cyclo := Int × Int
def add (u v : Cyclo) : Cyclo := (u.1 + v.1, u.2 + v.2)
def mul (u v : Cyclo) : Cyclo :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)
def powW (i : Int) : Cyclo :=
  if i % 3 == 0 then (1,0) else if i % 3 == 1 then (0,1) else (-1,-1)

abbrev Rot := Fin 3
abbrev Parity := Fin 2

def rotation (a d : Rot) (c : Parity) : Nat :=
  ((if c = 0 then a.val else 3 - a.val) + d.val) % 3
def sign (c : Parity) : Int := if c = 0 then 1 else -1

/- The product s^b r^a · s^c r^d has parity b+c and the rotation below. -/
def target (a : Rot) (b : Parity) (d : Rot) (c : Parity)
    (k : Rot) (f : Parity) : Int :=
  if (b.val + c.val) % 2 = f.val ∧ rotation a d c = k.val then 1 else 0

/- Index of the monomial Q in the first factor plus its index in the
   third factor. Frequency ell and input-parity h label the six terms. -/
def exponent (b h f : Parity) : Nat :=
  (if b = 0 then 1 else 0) + (if h = f then 0 else 1)

def term (a : Rot) (b : Parity) (d : Rot) (c : Parity)
    (k : Rot) (f : Parity) (j : Rot) (h : Parity) (ell : Rot) : Cyclo :=
  if h = c ∧ exponent b h f = j.val then
    mul (mul (powW (-(sign h * (a.val : Int) * (ell.val : Int))))
      (powW (-((d.val : Int) * (ell.val : Int)))))
      (powW ((k.val : Int) * (ell.val : Int)))
  else (0,0)

def coefficient (a : Rot) (b : Parity) (d : Rot) (c : Parity)
    (k : Rot) (f : Parity) (j : Rot) : Cyclo :=
  let u := fun (h : Parity) (ell : Rot) => term a b d c k f j h ell
  add (add (add (u 0 0) (u 0 1)) (u 0 2))
      (add (add (u 1 0) (u 1 1)) (u 1 2))

def expected (a : Rot) (b : Parity) (d : Rot) (c : Parity)
    (k : Rot) (f : Parity) (j : Rot) : Int :=
  if j = 1 then target a b d c k f
  else if j = 0 ∧ b = 1 then target a 0 d c k f
  else if j = 2 ∧ b = 0 then target a 1 d c k f
  else 0

set_option maxRecDepth 3000 in
set_option maxHeartbeats 10000000 in
theorem sixTermCoefficientIdentity :
    ∀ (a : Rot) (b : Parity) (d : Rot) (c : Parity)
      (k : Rot) (f : Parity) (j : Rot),
    coefficient a b d c k f j = (3 * expected a b d c k f j, 0) := by
  decide

def errorCount : Nat :=
  ((List.ofFn fun (a : Rot) =>
    ((List.ofFn fun (d : Rot) =>
      ((List.ofFn fun (c : Parity) =>
        ((List.ofFn fun (k : Rot) =>
          ((List.ofFn fun (f : Parity) => (expected a 1 d c k f 0).toNat)).sum)).sum)).sum)).sum)).sum

theorem residualHasEighteenUnits : errorCount = 18 := by decide

#print axioms sixTermCoefficientIdentity
#print axioms residualHasEighteenUnits
end S3SixTerm
