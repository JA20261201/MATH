import ThreeSteps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace ThreeBlock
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
    (hodd : E%2=1) (hdiv : 2*d^2 ∣ (d^l * E)*x) : 2 ∣ x := by
  have hdd : 2*d^l ∣ (d^l*E)*x := dvd_trans (mul_dvd_mul_left 2 (pow_dvd_pow d hl)) hdiv
  obtain ⟨t,ht⟩ := hdd
  have hh : E*x=2*t := by
    apply mul_left_cancel₀ (pow_ne_zero l hd) (b := E*x) (c := 2*t)
    linear_combination ht
  have hc := congrArg (fun z:ℤ => z%2) hh
  change (E*x)%2 = (2*t)%2 at hc
  rw [Int.mul_emod, hodd] at hc
  omega

theorem two_rows {d Q x y a b c e : ℤ} (hd : d ≠ 0) (hde : 2 ∣ d)
     (hq : 2*d^2 ∣ Q) (ha : Ternary a) (hb : Ternary b)
     (hc : Ternary c) (he : Ternary e) (empty : a=0 ∨ b=0 ∨ c=0 ∨ e=0)
     (row₁ : Q ∣ (d+a)*x+b*y) (row₂ : Q ∣ c*x+(d+e)*y) : 2∣x ∧ 2∣y := by
  let D := (d+a)*(d+e)-b*c
  obtain ⟨u,hu⟩ := row₁
  obtain ⟨v,hv⟩ := row₂
  have dx : 2*d^2 ∣ D*x := by
    apply dvd_trans hq
    refine ⟨(d+e)*u-b*v,?_⟩
    dsimp [D]
    linear_combination (d+e)*hu - b*hv
  have dy : 2*d^2 ∣ D*y := by
    apply dvd_trans hq
    refine ⟨(d+a)*v-c*u,?_⟩
    dsimp [D]
    linear_combination (d+a)*hv - c*hu
  have split : ∃ l : ℕ, ∃ E : ℤ, l≤2 ∧ E%2=1 ∧ D=d^l*E := by
    have eqD : D = d*(d+(a+e)) + (a*e-b*c) := by dsimp [D]; ring
    obtain ⟨t,ht⟩ := hde
    rcases three_corners ha hb hc he empty with hp|⟨hz,tr⟩
    · refine ⟨0,D,by decide,?_,by simp⟩
      rw [eqD,Int.add_emod,Int.mul_emod]
      have dm : d%2=0 := by omega
      rcases hp with h|h <;> norm_num [dm,h]
    · rcases tr with tr|tr|tr
      · refine ⟨2,1,by decide,by decide,?_⟩
        rw [eqD,hz,tr]; ring
      · refine ⟨1,d+1,by decide,by omega,?_⟩
        rw [eqD,hz,tr]; ring
      · refine ⟨1,d-1,by decide,by omega,?_⟩
        rw [eqD,hz,tr]; ring
  obtain ⟨l,E,hl,ho,hD⟩ := split
  rw [hD] at dx dy
  exact ⟨odd_scale_cancel hd hl ho dx,odd_scale_cancel hd hl ho dy⟩
#print axioms two_rows
end ThreeBlock
