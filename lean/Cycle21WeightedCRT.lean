import Std

/-!
Elementary kernel certificates for the weighted ternary CRT pencil theorem.
These statements do not formalize border rank, the p-adic graph argument, or
the full classification. No use of native_decide, sorry or additional axioms.
-/

namespace Cycle21WeightedCRT

abbrev Vec := Int × Int × Int
def mul (L : Int) (p q : Vec) : Vec :=
  (p.1*q.1 - L*(1-L)*(p.2.1*q.2.1+p.2.2*q.2.2) + L*L*(p.2.1*q.2.2+p.2.2*q.2.1),
   p.1*q.2.1+p.2.1*q.1+(1-L)*p.2.1*q.2.1+L*p.2.2*q.2.2,
   p.1*q.2.2+p.2.2*q.1+L*p.2.1*q.2.1+(1-L)*p.2.2*q.2.2)

def unitV : Vec := (1,0,0)
def x : Vec := (0,1,0)
def y : Vec := (0,0,1)
def negSum : Vec := (1,-1,-1)
def v : Vec := (0,1,-1)
def sc (a : Int) (u : Vec) : Vec := (a*u.1,a*u.2.1,a*u.2.2)
def addv (u w : Vec) : Vec := (u.1+w.1,u.2.1+w.2.1,u.2.2+w.2.2)

set_option maxHeartbeats 4000000

theorem mul_comm (L : Int) (a b : Vec) : mul L a b = mul L b a := by
  rcases a with ⟨a0,a1,a2⟩
  rcases b with ⟨b0,b1,b2⟩
  simp only [mul, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩

theorem mul_unit (L : Int) (a : Vec) : mul L unitV a = a := by
  rcases a with ⟨a,b,c⟩
  simp [mul, unitV]

theorem mul_assoc (L : Int) (a b c : Vec) :
    mul L (mul L a b) c = mul L a (mul L b c) := by
  rcases a with ⟨a0,a1,a2⟩
  rcases b with ⟨b0,b1,b2⟩
  rcases c with ⟨c0,c1,c2⟩
  simp only [mul, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩

theorem mul_linear (L a : Int) (u v w : Vec) :
    mul L (addv (sc a u) v) w = addv (sc a (mul L u w)) (mul L v w) := by
  rcases u with ⟨u0,u1,u2⟩
  rcases v with ⟨v0,v1,v2⟩
  rcases w with ⟨w0,w1,w2⟩
  simp only [mul, sc, addv, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩

theorem v_square (L : Int) : mul L v v = (-2*L,1,1) := by
  simp only [mul, v, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩
theorem v_cubic (L : Int) : mul L (mul L v v) v = sc (1-4*L) v := by
  rw [v_square]
  simp only [mul, sc, v, Prod.mk.injEq]
  exact ⟨by grind, by grind, by grind⟩
theorem root_separation (L : Int) : 1 - 4*L ≠ 0 := by omega
theorem endpoint_cyclic : mul 1 x x = y ∧ mul 1 x y = unitV ∧ mul 1 y y = x := by decide
theorem endpoint_split :
    mul 0 x x = x ∧ mul 0 y y = y ∧ mul 0 x y = (0,0,0) ∧
    mul 0 negSum negSum = negSum ∧ mul 0 negSum x = (0,0,0) ∧
    mul 0 negSum y = (0,0,0) ∧ addv negSum (addv x y) = unitV := by decide

theorem glue_first (m L a b : Int) (h : m ∣ L-1) :
    m ∣ (L*a+(1-L)*b)-a := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*(a-b), ?_⟩
  grind
theorem glue_second (m L a b : Int) (h : m ∣ L) :
    m ∣ (L*a+(1-L)*b)-b := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k*(a-b), ?_⟩
  grind
theorem cancel_unit_mod (p u inv a z k : Int) (hi : u*inv=1+p*a) (hz : u*z=p*k) :
    p ∣ z := by
  refine ⟨inv*k-a*z, ?_⟩
  grind

def det3 (a b c d e f g h i : Int) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
theorem triangle_identity (b0 b1 b2 c0 c1 c2 : Int) :
    det3 b0 (-c0) 0 0 b1 (-c1) (-c2) 0 b2 = b0*b1*b2 - c0*c1*c2 := by
  unfold det3
  grind

#print axioms mul_comm
#print axioms mul_unit
#print axioms mul_assoc
#print axioms mul_linear
#print axioms v_square
#print axioms v_cubic
#print axioms root_separation
#print axioms endpoint_cyclic
#print axioms endpoint_split
#print axioms glue_first
#print axioms glue_second
#print axioms cancel_unit_mod
#print axioms triangle_identity

end Cycle21WeightedCRT

