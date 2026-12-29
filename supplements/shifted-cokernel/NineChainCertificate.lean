import Std
/-!
Arithmetic certificates for the explicit nine-dimensional matrix family, not
a formal proof of the Smith/characteristic/adjugate or rank interfaces.
-/
namespace NineChainCertificate

def a (t : Int) := 157 + 1100*t
def d (t : Int) := 1213*a t
def valV (z x n nn : Int) := z*z*x-z*n+nn
def valW (z x nt : Int) := z*x-nt

def coord (i : Fin 9) (u v w x y z a b c : Int) : Int :=
  match i.val with
  | 0 => u | 1 => v | 2 => w | 3 => x | 4 => y
  | 5 => z | 6 => a | 7 => b | _ => c
def u (i : Fin 9) := coord i 132 132 176 176 25 75 75 125 1100
def n (i : Fin 9) := coord i (-88) (-88) 132 0 (-50) 0 (-25) 25 0
def nn (i : Fin 9) := coord i 0 0 (-44) 44 0 (-25) 25 0 0
def nt (i : Fin 9) := coord i 88 (-88) 0 0 25 (-25) (-25) 25 0
def v (t : Int) (i : Fin 9) := valV (d t) (u i) (n i) (nn i)
def w (t : Int) (i : Fin 9) := valW (d t) (u i) (nt i)

theorem baseDivV : ∀ i : Fin 9, (275:Int) ∣ valV 141 (u i) (n i) (nn i) := by decide
theorem baseDivW : ∀ i : Fin 9, (4:Int) ∣ valW 141 (u i) (nt i) := by decide

theorem divV (t : Int) (i : Fin 9) : (275:Int) ∣ v t i := by
  obtain ⟨g,hg⟩ := baseDivV i
  refine ⟨g+(692+4852*t)*((d t+141)*(u i)-n i),?_⟩
  unfold valV at hg
  unfold v valV d a
  grind

theorem divW (t : Int) (i : Fin 9) : (4:Int) ∣ w t i := by
  obtain ⟨g,hg⟩ := baseDivW i
  refine ⟨g + (47575+333575*t)*u i,?_⟩
  unfold valW at hg
  unfold w valW d a
  grind

theorem allV_iff (t z : Int) : (∀ i, z ∣ v t i) ↔ z ∣ 275 := by
  constructor
  · intro h
    have hd := Int.dvd_sub (h (6:Fin 9)) (h (5:Fin 9))
    have hh : z ∣ v t 5 - 3*(d t-2)*(v t 6-v t 5) :=
      Int.dvd_sub (h _) (Int.dvd_mul_of_dvd_right hd)
    have he : v t 5 - 3*(d t-2)*(v t 6-v t 5) = 275 := by
      change valV (d t) 75 0 (-25) - 3*(d t-2)*(valV (d t) 75 (-25) 25 - valV (d t) 75 0 (-25)) = 275
      unfold valV
      grind
    simpa [he] using hh
  · intro hz i
    exact Int.dvd_trans hz (divV t i)

theorem allW_iff (t z : Int) : (∀ i, z ∣ w t i) ↔ z ∣ 4 := by
  constructor
  · intro h
    let s := 142830+1000725*t
    have hd := Int.dvd_sub (h (1:Fin 9)) (h (0:Fin 9))
    have h1 : z ∣ w t 0 - s*(w t 1-w t 0) :=
      Int.dvd_sub (h _) (Int.dvd_mul_of_dvd_right hd)
    have e1 : w t 0 - s*(w t 1-w t 0) = 44 := by
      change valW (d t) 132 88 - s*(valW (d t) 132 (-88)-valW (d t) 132 88) = 44
      unfold valW d a s
      grind
    rw [e1] at h1
    have h2 : z ∣ w t 5-3*w t 4 := Int.dvd_sub (h _) (Int.dvd_mul_of_dvd_right (h _))
    have e2 : w t 5-3*w t 4 = 100 := by
      change valW (d t) 75 (-25)-3*valW (d t) 25 25=100
      unfold valW
      grind
    rw [e2] at h2
    exact (show z ∣ 16*44-7*100 by exact Int.dvd_sub (Int.dvd_mul_of_dvd_right h1) (Int.dvd_mul_of_dvd_right h2))
  · intro hz i
    exact Int.dvd_trans hz (divW t i)

theorem exactScale (t : Int) : (d t)^5 * 275 * 4 = 1334300*(a t)*(d t)^4 := by
  unfold d
  grind

theorem literalExcess :
    157*(190441:Int)^4 - 190441^2*(190441+1)^2 = 205194814851750524173593 := by decide

#print axioms baseDivV
#print axioms baseDivW
#print axioms divV
#print axioms divW
#print axioms allV_iff
#print axioms allW_iff
#print axioms exactScale
#print axioms literalExcess
end NineChainCertificate
