import Std

/-!
The field with four elements in coordinates a+bω, ω²=1+ω.
The mixed Gram example checks exact finite arithmetic, including
the basis change, nondegeneracy and the anisotropic/nonalternating
properties used in the example. No abstract connected-sum theorem
is inferred from these computations.
-/
namespace MixedGram

structure F4 where
  a : Bool
  b : Bool
  deriving DecidableEq, Repr

def zero : F4 := ⟨false, false⟩
def one : F4 := ⟨true, false⟩
def w : F4 := ⟨false, true⟩
def w2 : F4 := ⟨true, true⟩

def add (x y : F4) : F4 := ⟨xor x.a y.a, xor x.b y.b⟩
def mul (x y : F4) : F4 :=
  ⟨xor (x.a && y.a) (x.b && y.b),
    xor (xor (x.a && y.b) (x.b && y.a)) (x.b && y.b)⟩

def inv (x : F4) : F4 := mul x x

theorem addComm (x y : F4) : add x y = add y x := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem addAssoc (x y z : F4) : add (add x y) z = add x (add y z) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem addZero (x : F4) : add x zero = x := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> decide

theorem addSelf (x : F4) : add x x = zero := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> decide

theorem mulComm (x y : F4) : mul x y = mul y x := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem mulAssoc (x y z : F4) : mul (mul x y) z = mul x (mul y z) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem mulZero (x : F4) : mul x zero = zero := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> decide

theorem mulOne (x : F4) : mul x one = x := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> decide

theorem distrib (x y z : F4) : mul x (add y z) = add (mul x y) (mul x z) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  obtain ⟨e,f⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem mulInv (x : F4) (h : x ≠ zero) : mul x (inv x) = one := by
  obtain ⟨a,b⟩ := x
  cases a <;> cases b <;> first | decide | exact False.elim (h rfl)

theorem distinct : zero ≠ one := by decide

theorem quadratic : mul w w = w2 ∧ w2 = add one w ∧ mul w w2 = one := by decide

structure V3 where
  x : F4
  y : F4
  z : F4
  deriving DecidableEq, Repr

def scale (a : F4) (x : V3) : V3 := ⟨mul a x.x, mul a x.y, mul a x.z⟩
def plus (x y : V3) : V3 := ⟨add x.x y.x, add x.y y.y, add x.z y.z⟩
def vzero : V3 := ⟨zero, zero, zero⟩

def gram (x y : V3) : F4 :=
  add (mul x.x y.x) (mul w (add (mul x.y y.y) (mul x.z y.z)))

def D : V3 := ⟨one, one, one⟩
def H : V3 := ⟨zero, w2, w2⟩
def Z : V3 := ⟨w2, one, zero⟩

theorem gramValues : 
    gram D D = one ∧ gram D H = zero ∧ gram D Z = one ∧
    gram H D = zero ∧ gram H H = zero ∧ gram H Z = one ∧
    gram Z D = one ∧ gram Z H = one ∧ gram Z Z = zero := by decide

def basis (t : V3) : V3 := plus (plus (scale t.x D) (scale t.y H)) (scale t.z Z)

/-- In original coordinates (x,y,z), new coefficients are obtained
    from c=y+z, a=x+ω²c, b=ω(z+a). -/
def unbasis (v : V3) : V3 :=
  let c := add v.y v.z
  let a := add v.x (mul w2 c)
  let b := mul w (add v.z a)
  ⟨a,b,c⟩

theorem basisLeftInv (v : V3) : unbasis (basis v) = v := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem basisRightInv (v : V3) : basis (unbasis v) = v := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem nondegenerate (v : V3)
    (a : gram v D = zero) (b : gram v H = zero) (c : gram v Z = zero) : v = vzero := by
  obtain ⟨⟨i,j⟩,⟨k,l⟩,⟨m,n⟩⟩ := v
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> cases n <;>
    first
    | rfl
    | exact False.elim (by revert a; decide)
    | exact False.elim (by revert b; decide)
    | exact False.elim (by revert c; decide)

theorem nonalternating : ∃ x : V3, gram x x ≠ zero :=
  ⟨D, by decide⟩

theorem planeAlternating (v : F4 × F4) :
    gram (plus (scale v.1 H) (scale v.2 Z)) (plus (scale v.1 H) (scale v.2 Z)) = zero := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := v
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end MixedGram

#print axioms MixedGram.zero
#print axioms MixedGram.one
#print axioms MixedGram.w
#print axioms MixedGram.w2
#print axioms MixedGram.add
#print axioms MixedGram.mul
#print axioms MixedGram.inv
#print axioms MixedGram.addComm
#print axioms MixedGram.addAssoc
#print axioms MixedGram.addZero
#print axioms MixedGram.addSelf
#print axioms MixedGram.mulComm
#print axioms MixedGram.mulAssoc
#print axioms MixedGram.mulZero
#print axioms MixedGram.mulOne
#print axioms MixedGram.distrib
#print axioms MixedGram.mulInv
#print axioms MixedGram.distinct
#print axioms MixedGram.quadratic
#print axioms MixedGram.scale
#print axioms MixedGram.plus
#print axioms MixedGram.vzero
#print axioms MixedGram.gram
#print axioms MixedGram.D
#print axioms MixedGram.H
#print axioms MixedGram.Z
#print axioms MixedGram.gramValues
#print axioms MixedGram.basis
#print axioms MixedGram.unbasis
#print axioms MixedGram.basisLeftInv
#print axioms MixedGram.basisRightInv
#print axioms MixedGram.nondegenerate
#print axioms MixedGram.nonalternating
#print axioms MixedGram.planeAlternating
