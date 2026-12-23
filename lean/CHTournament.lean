import CHResidual

/-!
# The tournament case of the residual inequality

This is Lemma 2 of Bourneuf, Charbit, Coulomb and Thomassé,
arXiv:2611.32872. Count boundary incidences in both orders of each pair.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.SNC

variable {α : Type*} [DecidableEq α] {G : α → α → Prop}
  {V : Finset α} {H : α → Finset α} {i j : α}

/-- A residual boundary incidence survives in the original rows or in
the opposite direction. -/
private theorem transfer (h : Ext G V H)
    (full : ∀ i ∈ V, ∀ j ∈ V, j ∈ H i ∨ i ∈ H j)
    (hi : i ∈ V) (hj : j ∈ V) (inc : j ∈ bd G V (res G V H i)) :
    j ∈ bd G V (H i) ∨ i ∈ bd G V (H j) := by
  obtain ⟨hit,miss⟩ := mem_sdiff.mp inc
  by_cases ij : j ∈ H i
  · right
    apply mem_sdiff.mpr
    constructor
    · by_contra outside
      apply miss
      refine mem_filter.mpr ⟨hj, ?_⟩
      intro u hu ui
      rcases full u hu j hj with uj | ju
      · exact uj
      · exact (outside (reach_mono G V (singleton_subset_iff.mpr ju) ui)).elim
    · intro ji
      have eq := h.asym i hi j hj ij ji
      exact miss (eq ▸ res_self h hi : j ∈ res G V H i)
  · exact Or.inl (mem_sdiff.mpr ⟨reach_mono G V (restrict_res G H hi) hit,ij⟩)

/-- Both directions cannot occur in the residual boundary because turning
the residual gives an oriented extension. -/
private theorem no_opposite (h : Ext G V H) (hi : i ∈ V) (hj : j ∈ V)
    (ij : j ∈ bd G V (res G V H i)) (ji : i ∈ bd G V (res G V H j)) : False := by
  obtain ⟨hit,miss⟩ := mem_sdiff.mp ij
  have eq := (turn h).asym i hi j hj hit (mem_sdiff.mp ji).1
  subst j
  exact miss (res_self h hi)

private def incidence (G : α → α → Prop) (V : Finset α)
    (K : α → Finset α) (x y : α) : ℕ :=
  if y ∈ bd G V (K x) then 1 else 0

private theorem two_orders (G : α → α → Prop) (V : Finset α) (K : α → Finset α) :
    (∑ x ∈ V, ∑ y ∈ V, (incidence G V K x y + incidence G V K y x)) =
      total G V K + total G V K := by
  have rows : (∑ x ∈ V, ∑ y ∈ V, incidence G V K x y) = total G V K := by
    refine sum_congr rfl fun x _ => ?_
    have sub : bd G V (K x) ⊆ V := sdiff_subset.trans (filter_subset _ _)
    unfold incidence
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub]
    simp
  simp only [sum_add_distrib]
  exact congrArg₂ (· + ·) rows (sum_comm.trans rows)

theorem tournament (h : Ext G V H)
    (full : ∀ i ∈ V, ∀ j ∈ V, j ∈ H i ∨ i ∈ H j) :
    total G V (res G V H) ≤ total G V H := by
  have pairs (i : α) (hi : i ∈ V) (j : α) (hj : j ∈ V) :
      incidence G V (res G V H) i j + incidence G V (res G V H) j i ≤
      incidence G V H i j + incidence G V H j i := by
    unfold incidence
    by_cases a : j ∈ bd G V (res G V H i)
    · rw [ite_eq_left a, ite_eq_right (no_opposite h hi hj a)]
      rcases transfer h full hi hj a with b | b <;> rw [ite_eq_left b] <;> omega
    rw [ite_eq_right a]
    by_cases b : i ∈ bd G V (res G V H j)
    · rw [ite_eq_left b]
      rcases transfer h full hj hi b with c | c <;> rw [ite_eq_left c] <;> omega
    rw [ite_eq_right b]
    exact Nat.zero_le _
  have bound := sum_le_sum (fun x hx => sum_le_sum (pairs x hx))
  rw [two_orders, two_orders] at bound
  omega

end CH.SNC

#print axioms CH.SNC.tournament
