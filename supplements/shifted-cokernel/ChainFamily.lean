import ChainHeight

/-!
An infinite family of genuine length-four controls.
The matrix below is A, with negative shifted eigenvalue.
-/
namespace LongChain.Example
open LongChain
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

def row (a b c d e : Int) : Vec 5 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e
def mat (a b c d e : Vec 5) : Mat 5 := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e
def a (t : Int) := 17*t+1
def b (t : Int) := 19*t+1
def d (t : Int) := 19*a t
def y (t : Int) := 24548*t*t+2888*t+85
def A (t : Int) : Mat 5 := mat
  (row (-t) (-t) (-4*t) (-4*t) (-(17*t+1)))
  (row (-t) (-t) (-4*t) (-4*t) (-(17*t+1)))
  (row (-(4*t+1)) (-4*t) (-(16*t+1)) (-(16*t+1)) (-(68*t+4)))
  (row (-4*t) (-4*t) (-(16*t+1)) (-(16*t+1)) (-(68*t+4)))
  (row (-(17*t+1)) (-(17*t+1)) (-(68*t+4)) (-(68*t+4)) (-(289*t+17)))

def v (t : Int) := row (d t*b t) (d t*b t) (y t+b t) (y t) (d t*d t)
def w (t : Int) := row (d t+2) (d t-2) (4*d t) (4*d t) (17*d t)

theorem sum5 (f : Vec 5) :
    sum f = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) := by rfl

theorem dot5 (x y : Vec 5) :
    dot x y = x 0*y 0 + (x 1*y 1 + (x 2*y 2 + (x 3*y 3 + (x 4*y 4 + 0)))) :=
  sum5 _

theorem fin5 (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega

theorem controlDot (t : Int) : dot (v t) (w t) = 19*(d t)^3 := by
  change (d t*b t)*(d t+2) + ((d t*b t)*(d t-2) + ((y t+b t)*(4*d t) +
    (y t*(4*d t) + ((d t*d t)*(17*d t) + 0)))) = 19*(d t)^3
  unfold d a b y
  grind

theorem primitiveRight (t : Int) : 17*v t 3 - 4*v t 4 = 1 := by
  dsimp [v,row,d,a,b,y]
  grind

theorem gcdLeft (t k : Int) : (∀ i, k ∣ w t i) ↔ k ∣ 2 ∧ k ∣ d t := by
  constructor
  · intro h
    have e1 : k ∣ d t+2 := h 0
    have e2 : k ∣ 4*d t := h 2
    have e3 : k ∣ 17*d t := h 4
    have e4 := Int.dvd_sub e3 (show k ∣ 4*(4*d t) from Int.dvd_mul_of_dvd_right e2)
    have e5 : k ∣ d t := by
      rw [show 17*d t - 4*(4*d t) = d t by grind] at e4
      exact e4
    exact ⟨by simpa [show d t + 2 - d t = 2 by omega] using Int.dvd_sub e1 e5,e5⟩
  · rintro ⟨h2,hd⟩ i
    rcases fin5 i with rfl|rfl|rfl|rfl|rfl
    · exact Int.dvd_add hd h2
    · exact Int.dvd_sub hd h2
    · exact Int.dvd_mul_of_dvd_right hd
    · exact Int.dvd_mul_of_dvd_right hd
    · exact Int.dvd_mul_of_dvd_right hd


theorem row0 (a b c d e : Int) : row a b c d e 0 = a := rfl
theorem row1 (a b c d e : Int) : row a b c d e 1 = b := rfl
theorem row2 (a b c d e : Int) : row a b c d e 2 = c := rfl
theorem row3 (a b c d e : Int) : row a b c d e 3 = d := rfl
theorem row4 (a b c d e : Int) : row a b c d e 4 = e := rfl
theorem mat0 (a b c d e : Vec 5) : mat a b c d e 0 = a := rfl
theorem mat1 (a b c d e : Vec 5) : mat a b c d e 1 = b := rfl
theorem mat2 (a b c d e : Vec 5) : mat a b c d e 2 = c := rfl
theorem mat3 (a b c d e : Vec 5) : mat a b c d e 3 = d := rfl
theorem mat4 (a b c d e : Vec 5) : mat a b c d e 4 = e := rfl

macro "checkRows" : tactic => `(tactic| (
  funext i
  rcases fin5 i with h|h|h|h|h <;> subst i <;>
    simp only [sum5,dot5,A,d,a,b,y,v,w,tr,mv,zero,row0,row1,row2,row3,row4,mat0,mat1,mat2,mat3,mat4] <;> grind))

theorem rightVec (t : Int) : right (A t) (d t) (v t) := by
  intro i
  rcases fin5 i with rfl|rfl|rfl|rfl|rfl <;>
    simp only [dot5,A,d,a,b,y,v,mv,row0,row1,row2,row3,row4,mat0,mat1,mat2,mat3,mat4] <;> grind

theorem leftVec (t : Int) : right (tr (A t)) (d t) (w t) := by
  intro i
  rcases fin5 i with rfl|rfl|rfl|rfl|rfl <;>
    simp only [dot5,A,d,a,w,tr,mv,row0,row1,row2,row3,row4,mat0,mat1,mat2,mat3,mat4] <;> grind

theorem norm (t : Int) : energy (A t) = d t*d t+1 := by
  simp only [energy,sq,sum5,dot5,A,d,a,row0,row1,row2,row3,row4,mat0,mat1,mat2,mat3,mat4]
  grind

theorem trSq (t : Int) : traceSq (A t) = d t*d t := by
  simp only [traceSq,sum5,dot5,A,d,a,tr,row0,row1,row2,row3,row4,mat0,mat1,mat2,mat3,mat4]
  grind

def chainRight (t : Int) : Chain (A t) where
  a := row (322*t + 19) (-t) (-4*t - 1) (-4*t) (-17*t - 1)
  b := row (19*t + 1) (19*t + 1) (-238*t - 14) (84*t + 5) (34*t + 2)
  c := row (-34*t - 2) (-34*t - 2) (-t) (18*t + 1) 0
  e := row 0 0 (17*t + 1) (-17*t - 1) 0
  ha := by checkRows
  hb := by checkRows
  hc := by checkRows
  he := by checkRows
  nz := by
    intro h
    have e := congrFun h 2
    change 17*t + 1 = 0 at e
    omega

def chainLeft (t : Int) : Chain (tr (A t)) where
  a := row (-4*t - 1) (-4*t) (307*t + 18) (-16*t - 1) (-68*t - 4)
  b := row (-238*t - 14) (69*t + 4) (-15*t - 1) (-15*t - 1) (17*t + 1)
  c := row (-t) (-16*t - 1) (-34*t - 2) (-34*t - 2) (17*t + 1)
  e := row (17*t + 1) (-17*t - 1) 0 0 0
  ha := by checkRows
  hb := by checkRows
  hc := by checkRows
  he := by checkRows
  nz := by
    intro h
    have e := congrFun h 0
    change 17*t + 1 = 0 at e
    omega



theorem familyBound (t g : Int) (w' : Vec 5)
    (ht : 0 ≤ t) (hg : 0 < g) (he : ∀ i, w t i = g*w' i) :
    (a t*g)*dot (v t) w' = (d t)^4 ∧
    2*(d t-1)*(a t*g) < (d t)^3 ∧ a t*g < (d t)^2 ∧ a t*g < d t*(d t+1) := by
  have he1 : w t = lin g w' 0 (zero 5) := by funext i; simp [lin, he i]
  have ed : dot (v t) (w t) = g*dot (v t) w' := by rw [he1,dotR]; simp
  have hm : (a t*g)*dot (v t) w' = (d t)^4 := by
    rw [Int.mul_assoc, ← ed,controlDot]
    unfold d
    grind
  have hd : 2 ≤ d t := by unfold d a; omega
  have hp : 0 < d t := by omega
  have hp3 := Int.mul_pos hp (Int.mul_pos hp hp)
  have ho : 0 ≤ dot (v t) w' := by
    apply Int.le_of_mul_le_mul_left _ hg
    rw [← ed,controlDot]
    grind
  have hv : v t ≠ zero 5 := by
    intro e
    have h := primitiveRight t
    rw [e] at h
    simp [zero] at h
  have hw : w' ≠ zero 5 := by
    intro e
    have h := he 0
    change d t+2 = g*w' 0 at h
    rw [e] at h
    simp [zero] at h
    omega
  have hl : right (tr (A t)) (d t) w' := by
    intro i
    have e := leftVec t i
    rw [he1, mvLin] at e
    apply Int.eq_of_mul_eq_mul_left (show g ≠ 0 by omega)
    unfold lin at e
    grind
  exact ⟨hm, fiveFromTrace (chainRight t) (chainLeft t) (rightVec t) hl hd hv hw
    (norm t) (trSq t) ho (Int.mul_pos (by unfold a; omega) hg) hm⟩

theorem mixedControl :
    let w' := row 172 170 684 684 2907
    d 1 = 342 ∧ 342 = 2 * 3^2 * (19 : Int) ∧
    (∀ i, w 1 i = 2*w' i) ∧ 2*a 1 = 36 ∧ dot (v 1) w' = 380016036 ∧
    36*dot (v 1) w' = 342^4 := by decide


end LongChain.Example

#print axioms LongChain.Example.controlDot
#print axioms LongChain.Example.primitiveRight
#print axioms LongChain.Example.gcdLeft
#print axioms LongChain.Example.rightVec
#print axioms LongChain.Example.leftVec
#print axioms LongChain.Example.norm
#print axioms LongChain.Example.trSq
#print axioms LongChain.Example.chainRight
#print axioms LongChain.Example.chainLeft
#print axioms LongChain.Example.familyBound
#print axioms LongChain.Example.mixedControl
