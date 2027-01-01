import Std
namespace Deficit

/-- Consequences of the actual nonnegative weighted deficit budget. -/
theorem budget (a L W G B Z P : Nat) (ha : 2≤a) (hL : 1≤L)
    (H : (a-1)*W+L*(G+Z)+(L-1)*B+2*P≤L) (hP : P≤B) :
    P=0 ∧ W+G+Z≤L ∧ G≤1 := by
  have HP : P=0 := by
    by_cases hz : P=0
    · exact hz
    · have hB : 1≤B := by omega
      have HB := Nat.mul_le_mul_left (L-1) hB
      rw [Nat.mul_one] at HB
      omega
  have HW := Nat.mul_le_mul_right W (show 1≤a-1 by omega)
  rw [Nat.one_mul] at HW
  have HGZ := Nat.mul_le_mul_right (G+Z) hL
  rw [Nat.one_mul] at HGZ
  have HG : G≤1 := by
    have h : L*G≤L := by
      have H' := Nat.mul_le_mul_left L (show G≤G+Z by omega)
      omega
    exact Nat.le_of_mul_le_mul_left (by simpa using h : L*G≤L*1) (by omega)
  exact ⟨HP,by omega,HG⟩

/-- The movement lower bound is incompatible with the deficit budget
as soon as (b-1)L≥2. This includes b≥3,L≥1 and b≥2,L≥2. -/
theorem movement_impossible (a L b W G B Z P : Nat)
    (ha : 2≤a) (hL : 1≤L) (hb : 1≤b) (hsep : 2≤(b-1)*L)
    (H : (a-1)*W+L*(G+Z)+(L-1)*B+2*P≤L) (hP : P≤B)
    (move : b*(L+1)*a≤(b+1+W+G+Z)*a+G+P) : False := by
  obtain ⟨HP,Hsum,HG⟩ := budget a L W G B Z P ha hL H hP
  have hright : b+1+W+G+Z≤b+1+L := by omega
  have hright' := Nat.mul_le_mul_right a hright
  have he : b*L=(b-1)*L+L := by
    calc
      b*L = ((b-1)+1)*L := by congr 1; omega
      _ = _ := by rw [Nat.add_mul,Nat.one_mul]
  have hleft : b+1+L+1≤b*(L+1) := by
    rw [Nat.mul_add,Nat.mul_one,he]
    omega
  have hleft' := Nat.mul_le_mul_right a hleft
  rw [Nat.add_mul,Nat.one_mul] at hleft'
  omega

theorem movement_impossible_b3 (a L b W G B Z P : Nat)
    (ha : 2≤a) (hL : 1≤L) (hb : 3≤b)
    (H : (a-1)*W+L*(G+Z)+(L-1)*B+2*P≤L) (hP : P≤B)
    (move : b*(L+1)*a≤(b+1+W+G+Z)*a+G+P) : False := by
  have HH := Nat.mul_le_mul_left (b-1) hL
  rw [Nat.mul_one] at HH
  exact movement_impossible a L b W G B Z P ha hL (by omega) (by omega) H hP move

theorem movement_impossible_L2 (a L b W G B Z P : Nat)
    (ha : 2≤a) (hL : 2≤L) (hb : 2≤b)
    (H : (a-1)*W+L*(G+Z)+(L-1)*B+2*P≤L) (hP : P≤B)
    (move : b*(L+1)*a≤(b+1+W+G+Z)*a+G+P) : False := by
  have HH := Nat.mul_le_mul_right L (show 1≤b-1 by omega)
  rw [Nat.one_mul] at HH
  exact movement_impossible a L b W G B Z P ha (by omega) (by omega) (by omega) H hP move

#print axioms Deficit.budget
#print axioms Deficit.movement_impossible
#print axioms Deficit.movement_impossible_b3
#print axioms Deficit.movement_impossible_L2
end Deficit
