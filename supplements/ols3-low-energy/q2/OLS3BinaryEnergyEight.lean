import Std

/-! Exact finite arithmetic for both quartic lifts and two punctures; the CP
decomposition and all-lifts lower bound are separate written mathematics. -/
namespace OLS3BinaryEnergyEight
set_option maxRecDepth 200000
set_option maxHeartbeats 0

structure Quart where
  c : Int
  t : Int
  s : Int
  u : Int
  deriving DecidableEq
def one : Quart := ⟨1,0,0,0⟩
def zero : Quart := ⟨0,0,0,0⟩
def rel (real : Bool) : Quart := if real then ⟨3,-10,5,2⟩ else ⟨-1,2,1,2⟩
def plus (a b : Quart) : Quart := ⟨a.c+b.c,a.t+b.t,a.s+b.s,a.u+b.u⟩
def sc (n : Int) (a : Quart) : Quart := ⟨n*a.c,n*a.t,n*a.s,n*a.u⟩
def shift (f a : Quart) : Quart := ⟨a.u*f.c,a.c+a.u*f.t,a.t+a.u*f.s,a.s+a.u*f.u⟩
def mul (f a b : Quart) : Quart :=
  let p := shift f a
  let q := shift f p
  plus (plus (sc b.c a) (sc b.t p)) (plus (sc b.s q) (sc b.u (shift f q)))
def h0 : List Quart := [⟨-1,0,2,2⟩,⟨1,-1,-1,2⟩,⟨2,0,2,2⟩]
def h1 : List Quart := [⟨2,2,2,0⟩,one,⟨0,1,0,0⟩]
def h2 : List Quart := [one,⟨-1,0,0,1⟩,⟨2,0,0,0⟩]
def h3 : List Quart := [one,⟨0,1,1,1⟩,⟨0,0,2,2⟩]
def traceForm (real : Bool) (p : Nat) : Int :=
  let f := rel real
  let z := mul f (mul f (h0.getD (p/27) zero) (h1.getD (p/9%3) zero))
    (mul f (h2.getD (p/3%3) zero) (h3.getD (p%3) zero))
  z.s+z.u
def delta (a p : Nat) : Int := if a==p then 1 else 0
def target (p : Nat) : Int := let a := p/27; let b := p/9%3
  if p/3%3 == (a+b)%3 && p%3 == (a+2*b)%3 then 1 else 0
def small (p : Nat) : Int := if [12,19,21,36].contains p then 1 else 0
def residual (p : Nat) : Int := small p + 2*delta 31 p
def full (real : Bool) (p : Nat) : Int := traceForm real p +2*delta 62 p
def lift (v r t : Int) : Int := (v-r-2*t)/4

theorem matched (real : Bool) (p : Fin 81) :
    full real p = residual p + 2*target p + 4*lift (full real p) (residual p) (target p) :=
  (by decide : ∀ b : Bool, ∀ i : Fin 81,
    full b i = residual i + 2*target i + 4*lift (full b i) (residual i) (target i)) real p
theorem one_deletion (real : Bool) (p : Fin 81) :
    (full real p -small p -2*(target p-delta 31 p))%4=0 :=
  (by decide : ∀ b : Bool, ∀ i : Fin 81, (full b i-small i-2*(target i-delta 31 i))%4=0) real p
theorem two_deletions (real : Bool) (p : Fin 81) :
    (traceForm real p -small p -2*(target p-delta 31 p-delta 62 p))%4=0 :=
  (by decide : ∀ b : Bool, ∀ i : Fin 81,
    (traceForm b i-small i-2*(target i-delta 31 i-delta 62 i))%4=0) real p
theorem full_energy : ((List.range 81).map fun i => (residual i)^2).sum=8 := by decide
theorem small_energy : ((List.range 81).map fun i => (small i)^2).sum=4 := by decide
theorem deleted_codewords : target 31=1 ∧ target 62=1 := by decide
def realPoly (t : Int) := (t^2-3*t+1)*(t^2+t-3)
theorem root_brackets :
  realPoly (-3)*realPoly (-2)<0 ∧ realPoly 0*realPoly 1<0 ∧
  realPoly 1*realPoly 2<0 ∧ realPoly 2*realPoly 3<0 := by decide

theorem absorb_word (a : Int) : ∃ b k : Int, b = a-2+4*k ∧ b^2 ≤ a^2+4 := by
  by_cases h : 0 ≤ a
  · exact ⟨a-2, 0, by omega, by grind⟩
  · exact ⟨a+2, 1, by omega, by grind⟩

#print axioms absorb_word
#print axioms matched
#print axioms one_deletion
#print axioms two_deletions
#print axioms full_energy
#print axioms small_energy
#print axioms deleted_codewords
#print axioms root_brackets
end OLS3BinaryEnergyEight
