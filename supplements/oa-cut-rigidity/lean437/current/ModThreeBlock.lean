import ModThreeSteps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace ModThreeBlock
variable {m : ℤ}
abbrev Ternary (x : ℤ) := x = 0 ∨ x = 1 ∨ x = -1
/-- A signed 2x2 block with at most 3 occupied corners has either odd
determinant or determinant zero; in the latter case its trace is 0 or ±1. -/
private lemma three_corners {a b c e : ℤ}
   (ha : Ternary a) (hb : Ternary b) (hc : Ternary c) (he : Ternary e)
   (empty : a=0 ∨ b=0 ∨ c=0 ∨ e=0) :
   (a*e-b*c = 1 ∨ a*e-b*c = -1) ∨ (a*e-b*c=0 ∧ Ternary (a+e)) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
    norm_num [Ternary] at *

private lemma odd_scale_cancel {d E x : ℤ} {l : ℕ} (hd : d ≠ 0) (hl : l≤2)
    (hodd : ∃ a u : ℤ, ModErrors.Sign a ∧ E = a+m*u) (hdiv : m*d^2 ∣ (d^l * E)*x) : m ∣ x := by
  have hdd : m*d^l ∣ (d^l*E)*x := dvd_trans (mul_dvd_mul_left m (pow_dvd_pow d hl)) hdiv
  obtain ⟨t,ht⟩ := hdd
  have hh : E*x=m*t := by
    apply mul_left_cancel₀ (pow_ne_zero l hd) (b := E*x) (c := m*t)
    linear_combination ht
  obtain ⟨a,u,ha,rE⟩ := hodd
  have eq : a*x=m*(t-u*x) := by rw [rE] at hh; linear_combination hh
  rcases ha with rfl | rfl
  · exact ⟨t-u*x, by simpa using eq⟩
  · refine ⟨-(t-u*x),?_⟩
    linear_combination -eq

theorem two_rows {d Q x y a b c e : ℤ} (hd : d ≠ 0) (hde : m ∣ d)
     (hq : m*d^2 ∣ Q) (ha : Ternary a) (hb : Ternary b)
     (hc : Ternary c) (he : Ternary e) (empty : a=0 ∨ b=0 ∨ c=0 ∨ e=0)
     (row₁ : Q ∣ (d+a)*x+b*y) (row₂ : Q ∣ c*x+(d+e)*y) : m∣x ∧ m∣y := by
  let D := (d+a)*(d+e)-b*c
  obtain ⟨u,hu⟩ := row₁
  obtain ⟨v,hv⟩ := row₂
  have dx : m*d^2 ∣ D*x := by
    apply dvd_trans hq
    refine ⟨(d+e)*u-b*v,?_⟩
    dsimp [D]
    linear_combination (d+e)*hu - b*hv
  have dy : m*d^2 ∣ D*y := by
    apply dvd_trans hq
    refine ⟨(d+a)*v-c*u,?_⟩
    dsimp [D]
    linear_combination (d+a)*hv - c*hu
  have split : ∃ l : ℕ, ∃ E : ℤ, l≤2 ∧ (∃ a u : ℤ, ModErrors.Sign a ∧ E=a+m*u) ∧ D=d^l*E := by
    have eqD : D = d*(d+(a+e)) + (a*e-b*c) := by dsimp [D]; ring
    obtain ⟨t,ht⟩ := hde
    rcases three_corners ha hb hc he empty with hp|⟨hz,tr⟩
    · refine ⟨0,D,by decide,?_,by simp⟩
      rcases hp with h|h
      · refine ⟨1,t*(d+(a+e)),Or.inl rfl,?_⟩
        rw [eqD,h]
        linear_combination (d+(a+e))*ht
      · refine ⟨-1,t*(d+(a+e)),Or.inr rfl,?_⟩
        rw [eqD,h]
        linear_combination (d+(a+e))*ht
    · rcases tr with tr|tr|tr
      · refine ⟨2,1,by decide,⟨1,0,Or.inl rfl,by ring⟩,?_⟩
        rw [eqD,hz,tr]; ring
      · refine ⟨1,d+1,by decide,⟨1,t,Or.inl rfl,by omega⟩,?_⟩
        rw [eqD,hz,tr]; ring
      · refine ⟨1,d-1,by decide,⟨-1,t,Or.inr rfl,by omega⟩,?_⟩
        rw [eqD,hz,tr]; ring
  obtain ⟨l,E,hl,ho,hD⟩ := split
  rw [hD] at dx dy
  exact ⟨odd_scale_cancel hd hl ho dx,odd_scale_cancel hd hl ho dy⟩
#print axioms two_rows
end ModThreeBlock
