import Std
/-!
Split rank-three local deformation: all 27 cleared rational coordinates and
its characteristic pencil. Arithmetic controls only; not a CP minimality,
p-adic CRT, Koszul lower bound or border-rank formalization.
-/
namespace ZeroDiagonalSplit
inductive L | a | b | c
open L
def v (a b c : Int) : L → Int
  | .a => a
  | .b => b
  | .c => c
def outer (u v w : L → Int) (i j k : L) : Int := u i * v j * w k

def target (q b₁ b₂ c₁ c₂ : Int) (i j k : L) : Int :=
  match i,j,k with
  | .b,.c,.a => b₁
  | .b,.a,.c => c₁
  | .c,.a,.b => b₂
  | .c,.b,.a => c₂
  | .b,.b,.b => q*b₂*c₂
  | .b,.c,.c => -q*c₁*b₁
  | _,_,_ => 0

def numerator (q b₁ b₂ c₁ c₂ : Int) (i j k : L) : Int :=
  outer (v 0 1 0) (v c₁ 0 (-q*c₁*b₁))
      (v (-2*b₂) 0 (2*q*c₁*b₂)) i j k +
  outer (v 0 1 1) (v (c₁*b₂) (q*b₂*c₂*c₁) 0)
      (v 1 (q*b₂) 0) i j k +
  outer (v 0 1 (-1)) (v (c₁*b₂) (-q*b₂*c₂*c₁) 0)
      (v 1 (-q*b₂) 0) i j k

theorem splitAllCoordinates (q b₁ b₂ c₁ c₂ : Int) (i j k : L) :
    numerator q b₁ b₂ c₁ c₂ i j k = 2*q*c₁*b₂*target q b₁ b₂ c₁ c₂ i j k := by
  cases i <;> cases j <;> cases k <;> simp [numerator, target, outer, v] <;> grind

def det3 (a b c d e f g h i : Int) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem splitPencilDet (x y q b₁ b₂ c₁ c₂ : Int) :
    det3 0 (b₂*y) (c₁*x)
      (c₂*y) (q*b₂*c₂*x) 0
      (b₁*x) 0 (-q*c₁*b₁*x) =
      q*b₁*b₂*c₁*c₂*x*(y-x)*(y+x) := by
  unfold det3
  grind

theorem productResidues (m a b c x y z : Int)
    (h1 : m ∣ a-x) (h2 : m ∣ b-y) (h3 : m ∣ c-z) :
    m ∣ a*b*c-x*y*z := by
  rw [show a*b*c-x*y*z = (a-x)*(b*c) + x*(b-y)*c + x*y*(c-z) by grind]
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_left h1)
    (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right h2)))
    (Int.dvd_mul_of_dvd_right h3)

theorem precisionAfterDivision (D Q P t : Int) (h : D^3*Q ∣ P-D^3*t) :
    ∃ H, P=D^3*H ∧ Q ∣ H-t := by
  obtain ⟨a,ha⟩ := h
  refine ⟨t+Q*a, ?_, a, ?_⟩ <;> grind

#print axioms splitAllCoordinates
#print axioms splitPencilDet
#print axioms productResidues
#print axioms precisionAfterDivision
end ZeroDiagonalSplit
