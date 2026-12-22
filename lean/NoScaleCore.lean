import RankSavingBlocks

/-! Output rounding with identical first and second factors. We put n+1 = r. -/
noncomputable section
open Finset
namespace Saving.NoScale
variable {ι β : Type} [Fintype β] {n q : ℕ}

def bits (n q : ℕ) := min q (3 * stepGrid n q)

theorem grid (hn : 2 ≤ n) (hq : 6 ≤ q) :
    let t := value n q
    1 ≤ t ∧ whole t ∧
    ∃ R : ℝ, 0 < R ∧ t ≤ 4*R ∧ (2:ℝ)^bits n q = R*t^2 ∧
      ∃ v : ℕ, (2:ℝ)^q = (2:ℝ)^bits n q*v := by
  let k := stepGrid n q
  obtain ⟨a,b,_⟩ := gridBounds (n:=n) (by omega) hq
  change q ≤ k*(n+1) at a
  change k*(n+1) ≤ q+n at b
  have h := Nat.mul_le_mul (show 3 ≤ n+1 by omega) (show k-1 ≤ k-1 by omega)
  rw [Nat.mul_sub (n+1),Nat.mul_one,mul_comm (n+1)] at h
  have h₁ : 2*k ≤ bits n q := by unfold bits; change _ ≤ min q (3*k); omega
  have h₂ : k ≤ bits n q - 2*k + 2 := by unfold bits; change _ ≤ min q (3*k) - _ + _; omega
  refine ⟨one_le_pow₀ (by norm_num),powWhole _,2^(bits n q - 2*k),by positivity,?_,?_,
    2^(q-bits n q),?_⟩
  · change (2:ℝ)^k ≤ _
    rw [mul_comm,show (4:ℝ)=2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) h₂
  · change _ = _ * ((2:ℝ)^k)^2
    rw [← pow_mul,mul_comm k,← pow_add,Nat.sub_add_cancel h₁]
  push_cast
  rw [← pow_add,Nat.add_sub_of_le (show bits n q ≤ q from min_le_left _ _)]

lemma truncateValue (R : ℝ) (h : 0 < R) (y : ℝ) :
    ∃ z : ℝ, whole (R*z) ∧ |z-y| ≤ 1/R := by
  refine ⟨(⌊R*y⌋:ℝ)/R,⟨⌊R*y⌋,by rw [mul_div_cancel₀ _ h.ne']⟩,?_⟩
  rw [div_sub' h.ne',abs_div,abs_of_pos h]
  apply div_le_div_of_nonneg_right _ h.le
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (R*y),Int.lt_floor_add_one (R*y)]

set_option maxHeartbeats 1200000 in
theorem roundCP (X Y : β → ι → ℝ) {t R K : ℝ}
    (ht : 0 < t) (hr : 0 < R) (tr : t ≤ 4*R) (hk : 0 ≤ K)
    (ix : ∀ j i, whole (X j i)) (bx : ∀ j i, |X j i| ≤ K*t) :
    ∃ A Z : Ten ι, CP (liftC A) (Fintype.card β) ∧ sym A ∧
      integerRows ((R*t^2) • A) ∧ bound Z ((Fintype.card β:ℝ)*(4*K^2)*t) ∧
      ∀ y z i, t^2*A y z i = (∑ j, X j i*X j y*Y j z) + Z y z i := by
  choose W hw using fun j z => truncateValue R hr (Y j z)
  let A : Ten ι := fun y z i => (∑ j, X j i*X j y*W j z)/t^2
  let Z : Ten ι := fun y z i => ∑ j, X j i*X j y*(W j z-Y j z)
  refine ⟨A,Z,⟨β,inferInstance,le_rfl,fun j i => X j i,fun j i => X j i,
    fun j z => ((W j z/t^2:ℝ):ℂ),?_⟩,?_,?_,?_,?_⟩
  · intro y z i
    change ((A y z i:ℝ):ℂ) = _
    simp only [A,Finset.sum_div,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_mul,
      mul_div_assoc]
  · intro y z i
    unfold A
    simp only [mul_comm (X _ i) (X _ y)]
  · intro y z i
    change whole (R*t^2*A y z i)
    unfold A
    rw [mul_assoc,mul_div_cancel₀ _ (by positivity),mul_sum]
    refine whole_sum _ _ (fun j _ => ?_)
    rw [mul_left_comm]
    exact whole_mul (whole_mul (ix j i) (ix j y)) (hw j z).1
  · intro y z i
    have h : ∀ j ∈ (univ : Finset β), |X j i*X j y*(W j z-Y j z)| ≤ 4*K^2*t := by
      intro j _
      rw [abs_mul,abs_mul]
      calc
        _ ≤ K*t*(K*t)*(1/R) := by gcongr <;> first | exact bx _ _ | exact (hw _ _).2
        _ = K^2*t*(t/R) := by ring
        _ ≤ K^2*t*4 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr tr) (by positivity)
        _ = _ := by ring
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans (by
      rw [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring)))
  intro y z i
  unfold A Z
  rw [mul_div_cancel₀ _ (by positivity),← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Saving.NoScale
end
#print axioms Saving.NoScale.grid
#print axioms Saving.NoScale.roundCP
