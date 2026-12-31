import TernaryMinor

/- Full determinant-rank proxy: eliminate the residual-minor premise via actual
   determinants and multilinearity. This proves existence of a nonzero 5-minor
   for every integer lift, without assuming a Smith basis or saturated kernel. -/
namespace TernaryCut
open Finset BigOperators Matrix

theorem det_zero_of_five_rows (n : ℕ) (A : Matrix (Fin (n+5)) (Fin (n+5)) ℤ)
    (r : Fin 5 → Fin (n+5)) (hr : Function.Injective r)
    (h : ∀ c : Fin 5 → Fin (n+5), (A.submatrix r c).det = 0) :
    A.det = 0 := by
  classical
  induction n with
  | zero =>
    let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective r
      ((Fintype.bijective_iff_injective_and_card r).mpr ⟨hr,rfl⟩)
    have hzero := h e
    change (A.submatrix e e).det = 0 at hzero
    rw [Matrix.det_submatrix_equiv_self] at hzero
    exact hzero
  | succ n ih =>
    have hex : ∃ i : Fin (n.succ+5), ∀ a, r a ≠ i := by
      by_contra! hh
      have hsurj : Function.Surjective r := hh
      have hc := Fintype.card_congr (Equiv.ofBijective r ⟨hr,hsurj⟩)
      simp at hc
    obtain ⟨i,hi⟩ := hex
    choose v hv using fun a => Fin.exists_succAbove_eq (hi a)
    have hvInj : Function.Injective v := by
      intro a b hab
      apply hr
      rw [← hv a, ← hv b,hab]
    rw [Matrix.det_succ_row A i]
    apply sum_eq_zero
    intro j _
    have hzero := ih (A.submatrix i.succAbove j.succAbove) v hvInj (by
      intro c
      have he : (A.submatrix i.succAbove j.succAbove).submatrix v c =
          A.submatrix r (fun a => j.succAbove (c a)) := by
        ext a b
        simp [hv a]
      rw [he,h])
    rw [hzero,mul_zero]

theorem det_add_by_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℤ) :
    (A+B).det = ∑ s : Finset ι, (Matrix.of (s.piecewise A B)).det := by
  exact (Matrix.detRowAlternating : (ι → ℤ) [⋀^ι]→ₗ[ℤ] ℤ).map_add_univ A B

theorem det_add_zero_of_five_minors_general (n : ℕ) (hn : 4 ≤ n)
    (A B : Matrix (Fin (n+5)) (Fin (n+5)) ℤ)
    (ha : ∀ r c : Fin 5 → Fin (n+5), (A.submatrix r c).det = 0)
    (hb : ∀ r c : Fin 5 → Fin (n+5), (B.submatrix r c).det = 0) :
    (A+B).det = 0 := by
  classical
  rw [det_add_by_rows]
  apply sum_eq_zero
  intro s _
  by_cases hs : 5 ≤ s.card
  · obtain ⟨e⟩ : Nonempty (Fin 5 ↪ ↥s) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact hs)
    let r : Fin 5 → Fin (n+5) := fun a => (e a).val
    have hr : Function.Injective r := fun a b h => e.injective (Subtype.ext h)
    apply det_zero_of_five_rows n _ r hr
    intro c
    have hd : (Matrix.of (s.piecewise A B)).submatrix r c = A.submatrix r c := by
      ext a b
      exact congrFun (s.piecewise_eq_of_mem A B (e a).property) (c b)
    rw [hd,ha r c]
  · have hsc : 5 ≤ (sᶜ : Finset (Fin (n+5))).card := by
      rw [card_compl,Fintype.card_fin]
      omega
    obtain ⟨e⟩ : Nonempty (Fin 5 ↪ ↥(sᶜ : Finset (Fin (n+5)))) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact hsc)
    let r : Fin 5 → Fin (n+5) := fun a => (e a).val
    have hr : Function.Injective r := fun a b h => e.injective (Subtype.ext h)
    apply det_zero_of_five_rows n _ r hr
    intro c
    have hd : (Matrix.of (s.piecewise A B)).submatrix r c = B.submatrix r c := by
      ext a b
      exact congrFun (s.piecewise_eq_of_notMem A B (mem_compl.mp (e a).property)) (c b)
    rw [hd,hb r c]

theorem det_add_zero_of_five_minors (A B : Mat9)
    (ha : fiveMinorsZero A) (hb : fiveMinorsZero B) : (A+B).det = 0 :=
  det_add_zero_of_five_minors_general 4 (by decide) A B ha hb

theorem lift_difference_det_nonzero (M B : Mat9) : ((lift3 M B)-M).det ≠ 0 := by
  let N : Mat9 := Matrix.of fun a b => (if a=b then 1 else 0) + 3 * B a b
  let f := Int.castRingHom (ZMod 3)
  have hnz : N.det ≠ 0 := by
    intro h
    have hz3 : (3 : ZMod 3)=0 := by decide
    have hN : f.mapMatrix N = 1 := by
      ext a b
      change f (N a b) = _
      by_cases he : a=b
      · subst b; simp [N,f,hz3]
      · simp [N,f,he,hz3]
    have hh := f.map_det N
    rw [hN,Matrix.det_one,h,map_zero] at hh
    exact zero_ne_one hh
  have he : lift3 M B - M = (3:ℤ) • N := by
    ext a b
    simp only [Matrix.sub_apply,lift3,N,Matrix.of_apply,Matrix.smul_apply,zsmul_eq_mul]
    split <;> ring
  rw [he,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hnz

theorem nonzero_residual_minor (M B : Mat9)
    (hy : fiveMinorsZero (lift3 M B)) :
    ∃ (r c : Fin 5 ↪ Fin 9), (M.submatrix r c).det ≠ 0 := by
  classical
  have hne : ¬ fiveMinorsZero M := by
    intro hm
    have hneg : fiveMinorsZero (-M) := by
      intro r c
      have h : (-M).submatrix r c = -(M.submatrix r c) := rfl
      rw [h,Matrix.det_neg,hm,mul_zero]
    have hh := det_add_zero_of_five_minors (lift3 M B) (-M) hy hneg
    rw [← sub_eq_add_neg] at hh
    exact lift_difference_det_nonzero M B hh
  unfold fiveMinorsZero at hne
  push Not at hne
  obtain ⟨r,c,hd⟩ := hne
  have hr : Function.Injective r := by
    intro a b hab
    by_contra hh
    apply hd
    apply Matrix.det_zero_of_row_eq hh
    funext k
    simp [hab]
  have hc : Function.Injective c := by
    intro a b hab
    by_contra hh
    apply hd
    apply Matrix.det_zero_of_column_eq hh
    intro k
    simp [hab]
  exact ⟨⟨r,hr⟩,⟨c,hc⟩,hd⟩

/-- Fully joined arithmetic matrix theorem: every admissible integer lift
    has a nonzero five-by-five minor. This is a matrix determinantal statement
    over the integers, not a formalization of CP rank or complex border rank. -/
theorem ternary_five_minor_nonzero (M B : Mat9) (he : energy M ≤ 9) :
    ∃ (r c : Fin 5 ↪ Fin 9), ((lift3 M B).submatrix r c).det ≠ 0 := by
  classical
  have hn : ¬ fiveMinorsZero (lift3 M B) := by
    intro hy
    have hh := ternary_minor_bound M B hy (nonzero_residual_minor M B hy)
    omega
  unfold fiveMinorsZero at hn
  push Not at hn
  obtain ⟨r,c,hd⟩ := hn
  have hr : Function.Injective r := by
    intro a b hab
    by_contra hh
    apply hd
    apply Matrix.det_zero_of_row_eq hh
    funext k
    simp [hab]
  have hc : Function.Injective c := by
    intro a b hab
    by_contra hh
    apply hd
    apply Matrix.det_zero_of_column_eq hh
    intro k
    simp [hab]
  exact ⟨⟨r,hr⟩,⟨c,hc⟩,hd⟩

#print axioms det_zero_of_five_rows
#print axioms det_add_zero_of_five_minors
#print axioms lift_difference_det_nonzero
#print axioms nonzero_residual_minor
#print axioms ternary_five_minor_nonzero
end TernaryCut
