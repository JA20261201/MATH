import OAGeneralRigidity

namespace MediumJoinEnergy

/-- Strict energy exclusion at intermediate precision.  The joint charge
contains both long ordered pairs and short-center markers.  The cross-multiplied
budget works also for d = 2, when the linear marker charge alone is too large
for the equality-case argument of the high-precision theorem. -/
theorem energy_lower (n r j d2 E a f l M B G : ℕ)
    (hj : j ≤ n) (hr : r ≤ n-j)
    (hrank : n ≤ r+a+l)
    (he : d2*a+f ≤ E)
    (hav : M*l ≤ B*f*(f-1)+G*f)
    (hcut : B*(j*d2-1)*(j*d2-2)+G*(j*d2-1) < M*j) :
    j*d2 ≤ E := by
  by_contra! hsmall
  have hjal : j ≤ a+l := by omega
  have ha : a < j := by
    by_contra! haj
    have hlow : j*d2 ≤ d2*a := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left d2 haj
    omega
  let s := j-a
  have hs : 0 < s := by dsimp [s]; omega
  have hsj : s ≤ j := by dsimp [s]; omega
  have hsum : a+s=j := by dsimp [s]; omega
  have hmul : d2*a + d2*s = j*d2 := by rw [← Nat.mul_add,hsum,Nat.mul_comm]
  have hf : f < d2*s := by omega
  have hfd : f < j*d2 := by
    have h := Nat.mul_le_mul_left d2 hsj
    omega
  have hj0 : 0 < j := by omega
  have hds : 0 < d2*s := by omega
  have hdj : 0 < j*d2 := by omega
  have hratio : j*f ≤ s*(j*d2-1) := by
    have h := Nat.mul_le_mul_left j (show f ≤ d2*s-1 by omega)
    have heq : j*(d2*s-1)+j = s*(j*d2) := by
      calc
        _ = j*((d2*s-1)+1) := by ring
        _ = j*(d2*s) := by congr 1; omega
        _ = s*(j*d2) := by ring
    have heq' : s*(j*d2-1)+s = s*(j*d2) := by
      calc
        _ = s*((j*d2-1)+1) := by ring
        _ = s*(j*d2) := by congr 1; omega
    omega
  have hf2 : f-1 ≤ j*d2-2 := by omega
  have hlow : M*s ≤ M*l := Nat.mul_le_mul_left M (by dsimp [s]; omega)
  have hhigh : j*(B*f*(f-1)+G*f) ≤
      s*(B*(j*d2-1)*(j*d2-2)+G*(j*d2-1)) := by
    calc
      _ = B*(j*f)*(f-1)+G*(j*f) := by ring
      _ ≤ B*(s*(j*d2-1))*(j*d2-2)+G*(s*(j*d2-1)) := by gcongr
      _ = _ := by ring
  have hstrict := Nat.mul_lt_mul_of_pos_left hcut hs
  have hmult := Nat.mul_le_mul_left j (hlow.trans hav)
  have heq : s*(M*j) = j*(M*s) := by ring
  rw [heq] at hstrict
  omega

end MediumJoinEnergy
#print axioms MediumJoinEnergy.energy_lower
