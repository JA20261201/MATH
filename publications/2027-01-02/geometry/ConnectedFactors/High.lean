import Std

/-!
Nonunital product identities in the mixed-characteristic high-degree
example. The inputs e1,e2 represent the two uniformizer elements,
x1,x2 the two degree-(d−1) monomials, and s the identified socle.
The product table of those four elements is supplied. No assumption
about the desired new factors or their multiplication is supplied.
-/
namespace High

structure Table (A : Type) [Zero A] [Add A] [Neg A] [Mul A] where
  addComm : ∀ a b : A, a + b = b + a
  addAssoc : ∀ a b c : A, (a + b) + c = a + (b + c)
  addZero : ∀ a : A, a + 0 = a
  addNeg : ∀ a : A, a + -a = 0
  negZero : -(0 : A) = 0
  mulComm : ∀ a b : A, a * b = b * a
  mulAdd : ∀ a b c : A, a * (b + c) = a * b + a * c
  mulNeg : ∀ a b : A, a * -b = -(a * b)
  e1 : A
  e2 : A
  x1 : A
  x2 : A
  s : A
  e1sq : e1 * e1 = 0
  e2sq : e2 * e2 = 0
  x1sq : x1 * x1 = 0
  x2sq : x2 * x2 = 0
  es : e1 * e2 = 0
  xs : x1 * x2 = 0
  left : e1 * x1 = s
  right : e2 * x2 = s
  cross12 : e1 * x2 = 0
  cross21 : e2 * x1 = 0

namespace Table
variable {A : Type} [Zero A] [Add A] [Neg A] [Mul A]
variable (T : Table A)

def t : A := T.x1 + T.x2
def h : A := T.e1 + T.t
def g : A := T.e2 + -T.t
def p : A := T.e1 + T.e2

include T in
theorem zeroAdd (a : A) : 0 + a = a := (T.addComm 0 a).trans (T.addZero a)

include T in
theorem negAdd (a : A) : -a + a = 0 := (T.addComm (-a) a).trans (T.addNeg a)

include T in
theorem cancel (a b c : A) (eq : a + b = a + c) : b = c := by
  have h := congrArg (fun x => -a + x) eq
  change -a + (a + b) = -a + (a + c) at h
  rw [← T.addAssoc, ← T.addAssoc, T.negAdd, T.zeroAdd, T.zeroAdd] at h
  exact h

include T in
theorem negNeg (a : A) : -(-a) = a := by
  apply T.cancel (-a)
  rw [T.addNeg, T.negAdd]

include T in
theorem negSum (a b : A) : -(a + b) = -a + -b := by
  apply T.cancel (a + b)
  rw [T.addNeg]
  symm
  calc
    (a + b) + (-a + -b) = a + (b + (-a + -b)) := T.addAssoc _ _ _
    _ = a + (-a + (b + -b)) := by
      rw [← T.addAssoc b, T.addComm b (-a), T.addAssoc (-a)]
    _ = 0 := by rw [T.addNeg, T.addZero, T.addNeg]

include T in
theorem wide (a b c d : A) :
    (a + b) * (c + d) = (a*c + a*d) + (b*c + b*d) := by
  rw [T.mulComm, T.mulAdd, T.mulComm (c+d) a, T.mulComm (c+d) b, T.mulAdd, T.mulAdd]

theorem tSquare : T.t*T.t = 0 := by
  unfold t
  rw [T.wide, T.x1sq, T.x2sq, T.xs, T.mulComm T.x2 T.x1, T.xs,
    T.addZero, T.addZero]

theorem e1t : T.e1*T.t = T.s := by
  unfold t
  rw [T.mulAdd, T.left, T.cross12, T.addZero]

theorem e2t : T.e2*T.t = T.s := by
  unfold t
  rw [T.mulAdd, T.cross21, T.right, T.zeroAdd]

theorem hsquare : T.h*T.h = T.s + T.s := by
  unfold h
  rw [T.wide, T.e1sq, T.e1t, T.mulComm T.t T.e1, T.e1t,
    T.tSquare, T.zeroAdd, T.addZero]

theorem gsquare : T.g*T.g = -(T.s + T.s) := by
  unfold g
  rw [T.wide, T.e2sq, T.mulNeg, T.e2t, T.mulComm (-T.t) T.e2, 
    T.mulNeg, T.e2t, T.mulComm (-T.t) (-T.t), T.mulNeg,
    T.mulComm (-T.t) T.t, T.mulNeg, T.tSquare, T.negZero, T.negZero,
    T.zeroAdd, T.addZero, T.negSum]

theorem orthogonal : T.h*T.g = 0 := by
  unfold h g
  rw [T.wide, T.es, T.mulNeg, T.e1t, T.mulComm T.t T.e2, T.e2t,
    T.mulNeg, T.tSquare, T.negZero, T.zeroAdd, T.addZero, T.negAdd]

theorem total : T.h + T.g = T.p := by
  unfold h g p
  rw [T.addAssoc, ← T.addAssoc T.t, T.addComm T.t T.e2,
    T.addAssoc T.e2, T.addNeg, T.addZero]

theorem ph : T.p*T.h = T.h*T.h := by
  rw [← T.total, T.mulComm, T.mulAdd, T.orthogonal, T.addZero]

theorem pg : T.p*T.g = T.g*T.g := by
  rw [← T.total, T.mulComm, T.mulAdd, T.mulComm T.g T.h, T.orthogonal, T.zeroAdd]

theorem phValue : T.p*T.h = T.s + T.s := T.ph.trans T.hsquare

theorem pgValue : T.p*T.g = -(T.s + T.s) := T.pg.trans T.gsquare

theorem hPreserve (u : A) (hu : T.t*u = 0) : T.h*u = T.e1*u := by
  unfold h
  rw [T.mulComm, T.mulAdd, T.mulComm u T.e1, T.mulComm u T.t, hu, T.addZero]

theorem gPreserve (u : A) (hu : T.t*u = 0) : T.g*u = T.e2*u := by
  unfold g
  rw [T.mulComm, T.mulAdd, T.mulNeg, T.mulComm u T.e2, T.mulComm u T.t,
    hu, T.negZero, T.addZero]

end Table
end High

#print axioms High.Table.t
#print axioms High.Table.h
#print axioms High.Table.g
#print axioms High.Table.p
#print axioms High.Table.zeroAdd
#print axioms High.Table.negAdd
#print axioms High.Table.cancel
#print axioms High.Table.negNeg
#print axioms High.Table.negSum
#print axioms High.Table.wide
#print axioms High.Table.tSquare
#print axioms High.Table.e1t
#print axioms High.Table.e2t
#print axioms High.Table.hsquare
#print axioms High.Table.gsquare
#print axioms High.Table.orthogonal
#print axioms High.Table.total
#print axioms High.Table.ph
#print axioms High.Table.pg
#print axioms High.Table.phValue
#print axioms High.Table.pgValue
#print axioms High.Table.hPreserve
#print axioms High.Table.gPreserve
