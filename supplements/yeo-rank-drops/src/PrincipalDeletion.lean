import ATG.Support.Basic
import ATG.RankModel
import Mathlib.Algebra.BigOperators.Fin

namespace ATG.PrincipalDeletion
open Matrix Finset

/-- Delete the same coordinate in the row and column spaces. -/
def principal {n : ℕ} {R : Type*} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (p : Fin (n+1)) : Matrix (Fin n) (Fin n) R :=
  A.submatrix p.succAbove p.succAbove

/-- Incident cost, counting the diagonal contribution only once. -/
def incident {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (p : Fin (n+1)) : ℕ :=
  (∑ j, (A p j).natAbs ^ 2) + ∑ i : Fin n, (A (p.succAbove i) p).natAbs ^ 2

theorem cost_split {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (p : Fin (n+1)) :
    Support.cost A = Support.cost (principal A p) + incident A p := by
  unfold Support.cost incident
  rw [Fin.sum_univ_succAbove _ p]
  have hs (i : Fin n) :
      (∑ j : Fin (n+1), (A (p.succAbove i) j).natAbs ^ 2) =
        (A (p.succAbove i) p).natAbs ^ 2 +
        ∑ j : Fin n, (A (p.succAbove i) (p.succAbove j)).natAbs ^ 2 :=
    Fin.sum_univ_succAbove _ p
  simp only [hs, Finset.sum_add_distrib, principal, Matrix.submatrix_apply]
  omega

theorem real_rank_mono {n : ℕ} (C : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (p : Fin (n+1)) :
    ((principal C p).map (fun z => (z : ℝ))).rank ≤
      (C.map (fun z => (z : ℝ))).rank := by
  exact Matrix.rank_submatrix_le (C.map (fun z => (z : ℝ))) p.succAbove p.succAbove

theorem principal_lift {n : ℕ} (d M : ℤ)
    (A K : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (p : Fin (n+1)) :
    principal (d • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) + A + (d*M) • K) p =
      d • (1 : Matrix (Fin n) (Fin n) ℤ) + principal A p + (d*M) • principal K p := by
  have hin : Function.Injective p.succAbove := (Fin.succAboveEmb p).injective
  ext i j
  simp only [principal, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hin.eq_iff]

/-- Deletion preserves the concrete Yeo integral model, with a deficit loss at most one,
and exactly subtracts the incident energy. -/
theorem delete_lift {n k : ℕ} (d M : ℤ)
    (A K : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (p : Fin (n+1))
    (hr : ((d • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) + A +
      (d*M) • K).map (fun z => (z : ℝ))).rank + k ≤ n+1) :
    ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + principal A p +
      (d*M) • principal K p).map (fun z => (z : ℝ))).rank + (k-1) ≤ n ∧
    Support.cost A = Support.cost (principal A p) + incident A p := by
  constructor
  · have hm := real_rank_mono (d • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) + A +
      (d*M) • K) p
    rw [principal_lift] at hm
    by_cases hk : k = 0
    · subst k
      simpa using Matrix.rank_le_card_width
        ((d • (1 : Matrix (Fin n) (Fin n) ℤ) + principal A p +
          (d*M) • principal K p).map (fun z => (z : ℝ)))
    · omega
  · exact cost_split A p

/-- The exact deletion budget composes one induction step, including equality. -/
theorem cost_induction {n k t : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (p : Fin (n+1))
    (hk : 1 ≤ k) (hi : t ≤ incident A p)
    (hc : (k-1)*t ≤ Support.cost (principal A p)) :
    k*t ≤ Support.cost A ∧
      (Support.cost A = k*t → incident A p = t ∧
        Support.cost (principal A p) = (k-1)*t) := by
  have hsum : (k-1)*t+t = k*t := by
    rw [← Nat.succ_mul]
    congr 1
    omega
  have hs := cost_split A p
  exact ⟨by omega, fun he => ⟨by omega, by omega⟩⟩

#print axioms cost_induction
#print axioms cost_split
#print axioms real_rank_mono
#print axioms principal_lift
#print axioms delete_lift
end ATG.PrincipalDeletion
