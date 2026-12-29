import Std

/-! Integral identities for the four-dimensional rank-three example.
Multiplication by four removes the common inverse denominator. -/
namespace Critical.Arrow

abbrev V := Int × Int × Int × Int
def a (s : Int) : Int := 2 * (s^2+s+1)
def b (s : Int) : Int := 2 * (s^2-s+1)
def c (s : Int) : Int := -(s^2)

def M (s : Int) (v : V) : V :=
  let (x,y,z,w) := v
  (y+z+w, x+a s*y, x+b s*z, x+c s*w)

def fourInv (s : Int) (v : V) : V :=
  let (x,y,z,w) := v
  let p := a s
  let q := b s
  let r := c s
  (-p*q*r*x+q*r*y+p*r*z+p*q*w,
   q*r*x+(q+r)*y-r*z-q*w,
   p*r*x-r*y+(p+r)*z-p*w,
   p*q*x-q*y-p*z+(p+q)*w)

def scale4 (v : V) : V :=
  (4*v.1,4*v.2.1,4*v.2.2.1,4*v.2.2.2)

theorem pairs (s : Int) : a s*b s+a s*c s+b s*c s=4 := by
  unfold a b c
  grind

theorem product (s : Int) : a s*b s*c s = -4*s^2*(s^4+s^2+1) := by
  unfold a b c
  grind

theorem inverseLeft (s : Int) (v : V) : fourInv s (M s v) = scale4 v := by
  obtain ⟨x,y,z,w⟩ := v
  simp only [fourInv,M,scale4,Prod.mk.injEq]
  have hp := pairs s
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

theorem inverseRight (s : Int) (v : V) : M s (fourInv s v) = scale4 v := by
  obtain ⟨x,y,z,w⟩ := v
  simp only [fourInv,M,scale4,Prod.mk.injEq]
  have hp := pairs s
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

def normal4 (s : Int) : V :=
  (a s*b s*c s,-(b s*c s),-(a s*c s),-(a s*b s))

theorem commonContraction (s : Int) : M s (normal4 s) = (-4,0,0,0) := by
  simp only [M,normal4,Prod.mk.injEq]
  have hp := pairs s
  grind

def C4 (w s : Int) (v : V) : V := fourInv w (M s v)

theorem witness (u v w : Int) :
    (M u (C4 w v (0,0,1,0))).2.1 - (M v (C4 w u (0,0,1,0))).2.1 =
    8*w*w*(u-w)*(v-w)*(v-u) := by
  simp only [M,C4,fourInv,a,b,c]
  grind

theorem noncommuting (u v w : Int) (hw : w ≠ 0)
    (hu : u ≠ w) (hv : v ≠ w) (hne : v ≠ u) :
    C4 w u (C4 w v (0,0,1,0)) ≠ C4 w v (C4 w u (0,0,1,0)) := by
  intro he
  have hh := congrArg (M w) he
  unfold C4 at hh
  rw [inverseRight,inverseRight] at hh
  have hg := congrArg (fun p : V => p.2.1) hh
  change 4*(M u (C4 w v (0,0,1,0))).2.1 =
         4*(M v (C4 w u (0,0,1,0))).2.1 at hg
  have h0 : 8*w*w*(u-w)*(v-w)*(v-u) = 0 := by
    rw [← witness]
    omega
  have h1 : u-w ≠ 0 := by omega
  have h2 : v-w ≠ 0 := by omega
  have h3 : v-u ≠ 0 := by omega
  exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero
    (Int.mul_ne_zero (Int.mul_ne_zero (by decide : (8:Int) ≠ 0) hw) hw) h1) h2) h3 h0

#print axioms pairs
#print axioms product
#print axioms inverseLeft
#print axioms inverseRight
#print axioms commonContraction
#print axioms witness
#print axioms noncommuting
end Critical.Arrow
