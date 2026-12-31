import Std

/-! Finite integer certificate for the real cubic interpolation witness
at matched modulus 3. No native_decide, external prover, or finite census. -/
namespace OLS3TernaryCubic
set_option maxRecDepth 200000
set_option maxHeartbeats 0

structure Cub where
  c : Int
  t : Int
  s : Int
  deriving DecidableEq

def mul (x y : Cub) : Cub :=
  let s3 := x.t*y.s + x.s*y.t
  let s4 := x.s*y.s
  ⟨x.c*y.c - s3, x.c*y.t+x.t*y.c+3*s3-s4,
   x.c*y.s + x.t*y.t + x.s*y.c + 3*s4⟩

def one : Cub := ⟨1,0,0⟩
def c0 : List Cub := [one,⟨2,8,-1⟩,⟨-3,6,-3⟩]
def c1 : List Cub := [one,⟨1,1,-1⟩,⟨0,12,3⟩]
def c2 : List Cub := [one,⟨3,-3,-3⟩,⟨-1,1,1⟩]
def c3 : List Cub := [⟨6,-6,3⟩,one,⟨0,1,0⟩]
def rational (p : Nat) : Int :=
  ([1,7,-3] : List Int).getD (p/27) 0 * ([1,0,12] : List Int).getD (p/9%3) 0 *
  ([1,-3,1] : List Int).getD (p/3%3) 0 * ([6,1,1] : List Int).getD (p%3) 0
def cub (p : Nat) : Cub :=
  mul (mul (c0.getD (p/27) one) (c1.getD (p/9%3) one))
      (mul (c2.getD (p/3%3) one) (c3.getD (p%3) one))
def witness (p : Nat) : Int := (if p == 75 then 3 else 0) + rational p - (cub p).s

def target (p : Nat) : Int :=
  let a := p/27
  let b := p/9%3
  if p/3%3 == (a+b)%3 && p%3 == (a+2*b)%3 then 1 else 0
def residual (p : Nat) : Int :=
  if [1,2,10,37].contains p then 1 else
  if [11,17,28,29,34].contains p then -1 else 0
def lift (p : Nat) : Int := (witness p - residual p - 3*target p)/9
def cubicPoly (t : Int) := t^3-3*t+1

theorem coefficient_identity (p : Fin 81) :
    witness p = residual p + 3*target p + 9*lift p :=
  (by decide : ∀ i : Fin 81, witness i = residual i + 3*target i + 9*lift i) p
theorem residual_energy : ((List.range 81).map fun p => (residual p)^2).sum = 9 := by decide
theorem target_weight : ((List.range 81).map target).sum = 9 := by decide
theorem missing_target : target 75 = 1 := by decide
theorem lift_bound (p : Fin 81) : (lift p).natAbs ≤ 288 :=
  (by decide : ∀ i : Fin 81, (lift i).natAbs ≤ 288) p
theorem attained_lift_bound : ((List.range 81).map fun p => (lift p).natAbs).contains 288 = true := by decide
theorem real_root_brackets :
    cubicPoly (-2)*cubicPoly (-1)<0 ∧ cubicPoly 0*cubicPoly 1<0 ∧ cubicPoly 1*cubicPoly 2<0 := by decide
theorem one_row_product_bound (n : Fin 9) : n.val ≠ 0 → n.val ≤ 2^(n.val-1) :=
  (by decide : ∀ i : Fin 9, i.val ≠ 0 → i.val ≤ 2^(i.val-1)) n

#print axioms coefficient_identity
#print axioms residual_energy
#print axioms target_weight
#print axioms missing_target
#print axioms lift_bound
#print axioms attained_lift_bound
#print axioms real_root_brackets
#print axioms one_row_product_bound
end OLS3TernaryCubic
