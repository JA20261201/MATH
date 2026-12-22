import RankSavingBounds

/-! A fixed flattening minor certifies border rank, even when the output
vectors of different terms are linearly dependent. -/
noncomputable section
open Matrix Finset
namespace Saving

variable {ι β : Type} [Fintype ι]

private def minorMap (F : β → ι → ℂ) (z : β → ι) (A : CTen ι) : Matrix β β ℂ :=
  Matrix.of fun i j => ∑ x, ∑ y, A y (z i) x * F i x * F j y

private lemma minorEntry {α : Type} [Fintype α] (F : β → ι → ℂ) (z : β → ι)
    {A : CTen ι} {f g h : α → ι → ℂ}
    (e : ∀ y z x, A y z x = ∑ k, f k x * g k y * h k z) (i j : β) :
    minorMap F z A i j = ∑ k, ((f k ⬝ᵥ F i)*h k (z i))*(g k ⬝ᵥ F j) := by
  simp only [minorMap,of_apply,e,sum_mul]
  simp_rw [sum_comm (s:=univ (α:=ι)) (t:=univ (α:=α))]
  apply sum_congr rfl; intro k _
  simp only [dotProduct,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro x _
  apply sum_congr rfl; intro y _
  ring

/-- A biorthogonal family of input tests, with one nonvanishing output
coordinate per summand, forces at least as many complex border-rank terms. -/
theorem borderCertificate [Fintype β] [DecidableEq β] {A : Ten ι}
    {X F W : β → Vec ι} {c : β → ℝ}
    (orth : ∀ i j, X i ⬝ᵥ F j = if i=j then c i else 0)
    (hc : ∀ i, c i ≠ 0) (hw : ∀ i, ∃ z, W i z ≠ 0)
    (eq : ∀ y z x, A y z x = ∑ i, X i x * X i y * W i z) :
    ∀ m, border A m → Fintype.card β ≤ m := by
  choose z hz using hw
  let U := fun i x => (F i x:ℂ)
  let V := minorMap U z
  have co : Continuous V := by
    apply continuous_matrix
    intro i j
    simp only [V,minorMap,of_apply]
    fun_prop
  intro m hm
  by_contra! bad
  have sub : {T : CTen ι | CP T m} ⊆ {T | (V T).det = 0} := by
    rintro T ⟨α,fin,card,f,g,h,e⟩
    change (V T).det = 0
    by_contra ne
    let P : Matrix β α ℂ := Matrix.of fun i k => (f k ⬝ᵥ U i)*h k (z i)
    let Q : Matrix α β ℂ := Matrix.of fun k j => g k ⬝ᵥ U j
    have b : V T = P * Q := Matrix.ext fun i j => minorEntry U z e i j
    apply bad.not_ge
    rw [← Matrix.rank_of_isUnit (V T) ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ne)),b]
    exact (rank_mul_le_left P Q).trans ((rank_le_card_width P).trans card)
  have singular : (V (liftC A)).det = 0 :=
    closure_minimal sub (isClosed_eq co.matrix_det continuous_const) hm
  let Y := fun i x => (X i x:ℂ)
  have e (y r x) : liftC A y r x = ∑ k, Y k x * Y k y * (W k r:ℂ) := by
    simp [liftC,eq,Y]
  have dual (i j) : Y i ⬝ᵥ U j = if i=j then (c i:ℂ) else 0 := by
    by_cases h : i=j <;> simpa [Y,U,dotProduct,h] using congrArg (fun a : ℝ => (a:ℂ)) (orth i j)
  have diag : V (liftC A) = diagonal (fun i => (c i:ℂ)*W i (z i)*c i) := by
    apply Matrix.ext; intro i j
    unfold V
    rw [minorEntry U z e,diagonal_apply,sum_eq_single_of_mem i (mem_univ _)]
    · by_cases h : i=j <;> simp [dual,h]
    intro k _ h
    simp [dual,h]
  rw [diag,det_diagonal] at singular
  exact (prod_ne_zero_iff.mpr fun i _ => by simp [hc,hz]) singular

end Saving
end

#print axioms Saving.borderCertificate
