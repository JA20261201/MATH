import Std

/-!
Finite tangent and square maps in the mixed-characteristic example
B_a, a=0 or 1. Coordinates are over F₂; the vector basis is 2,y,z.
The tangent product has target basis 2y,2z,yz. The squared elements
in the top layer are read as coefficients of 2yz; q_a is independent
of the first tangent coordinate. This file checks the resulting maps,
not the derivation of these bases and identities in B_a.
-/
namespace Tangent

structure Vec where
  e : Bool
  y : Bool
  z : Bool
  deriving DecidableEq, Repr

def zero : Vec := ⟨false, false, false⟩

def wedge (x u : Vec) : Vec :=
  ⟨xor (x.e && u.y) (x.y && u.e),
    xor (x.e && u.z) (x.z && u.e),
    xor (x.y && u.z) (x.z && u.y)⟩

theorem wedgeZero (x u : Vec) :
    wedge x u = zero ↔ x = zero ∨ u = zero ∨ x = u := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,e,f⟩ := u
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem nonzeroOrthogonals {x u : Vec} (hx : x ≠ zero) (hu : u ≠ zero)
    (h : wedge x u = zero) : x = u := by
  rcases (wedgeZero x u).mp h with h' | h' | h'
  · exact False.elim (hx h')
  · exact False.elim (hu h')
  · exact h'

/-- Two nonzero direct summands cannot have identically zero cross products. -/
theorem noSplit (P Q : Vec → Prop)
    (disjoint : ∀ v, P v → Q v → v = zero)
    (orthogonal : ∀ x u, P x → Q u → wedge x u = zero)
    (hp : ∃ x, P x ∧ x ≠ zero) (hq : ∃ u, Q u ∧ u ≠ zero) : False := by
  obtain ⟨x, hx, hn⟩ := hp
  obtain ⟨u, hu, hm⟩ := hq
  have h := nonzeroOrthogonals hn hm (orthogonal x u hx hu)
  subst u
  exact hn (disjoint x hx hu)

def q (a : Bool) (x : Vec) : Bool :=
  xor (a && xor x.y x.z) (x.y && x.z)

def all : List Vec :=
  [⟨false,false,false⟩, ⟨false,false,true⟩,
   ⟨false,true,false⟩, ⟨false,true,true⟩,
   ⟨true,false,false⟩, ⟨true,false,true⟩,
   ⟨true,true,false⟩, ⟨true,true,true⟩]

theorem exhaustive (x : Vec) : x ∈ all := by
  obtain ⟨a,b,c⟩ := x
  cases a <;> cases b <;> cases c <;> decide

theorem distinct : all.Nodup := by decide

def weight (a : Bool) : Nat := (all.filter (q a)).length

theorem weightZero : weight false = 2 := by decide

theorem weightOne : weight true = 6 := by decide

theorem weightsDiffer : weight false ≠ weight true := by decide

end Tangent

#print axioms Tangent.zero
#print axioms Tangent.wedge
#print axioms Tangent.wedgeZero
#print axioms Tangent.nonzeroOrthogonals
#print axioms Tangent.noSplit
#print axioms Tangent.q
#print axioms Tangent.all
#print axioms Tangent.exhaustive
#print axioms Tangent.distinct
#print axioms Tangent.weight
#print axioms Tangent.weightZero
#print axioms Tangent.weightOne
#print axioms Tangent.weightsDiffer
