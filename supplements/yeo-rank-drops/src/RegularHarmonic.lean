import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Finset

namespace YeoRegular

variable {ι : Type*} [Fintype ι]

-- A regular nonnegative adjacency operator has no harmonic variation along
-- an arc.  This works for a balanced directed graph without using a
-- separate strongly-connected-components theorem.
theorem harmonic_energy
    (W : ι → ι → ℝ) (r : ℝ) (v : ι → ℝ)
    (hrow : ∀ i, ∑ j, W i j = r)
    (hcol : ∀ j, ∑ i, W i j = r)
    (harm : ∀ i, ∑ j, W i j * v j = r * v i) :
    ∑ i, ∑ j, W i j * (v i - v j)^2 = 0 := by
  classical
  have h₁ (i : ι) :
      ∑ j, W i j * (v i - v j)^2 =
        (∑ j, W i j * (v j)^2) - r * (v i)^2 := by
    calc
      _ = ∑ j, (W i j * (v i)^2 - (2 * v i) * (W i j * v j) +
            W i j * (v j)^2) :=
        sum_congr rfl (fun j _ => by ring)
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hrow, harm]
        ring
  calc
    _ = ∑ i, ((∑ j, W i j * (v j)^2) - r * (v i)^2) :=
      sum_congr rfl (fun i _ => h₁ i)
    _ = (∑ i, ∑ j, W i j * (v j)^2) - ∑ i, r * (v i)^2 :=
      by rw [sum_sub_distrib]
    _ = 0 := by
      rw [sum_comm]
      have h₂ (j : ι) : ∑ i, W i j * (v j)^2 = r * (v j)^2 := by
        rw [← sum_mul, hcol]
      rw [sum_congr rfl (fun j _ => h₂ j)]
      ring

theorem harmonic_edge_eq
    (W : ι → ι → ℝ) (r : ℝ) (v : ι → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j = r)
    (hcol : ∀ j, ∑ i, W i j = r)
    (harm : ∀ i, ∑ j, W i j * v j = r * v i)
    {i j : ι} (hij : 0 < W i j) : v i = v j := by
  classical
  have hz := harmonic_energy W r v hrow hcol harm
  have h₁ : W i j * (v i - v j)^2 ≤ ∑ t, W i t * (v i - v t)^2 :=
    single_le_sum (f := fun t => W i t * (v i - v t)^2) (fun t _ => mul_nonneg (hW i t) (sq_nonneg _)) (mem_univ j)
  have h₂ : (∑ t, W i t * (v i - v t)^2) ≤
      ∑ s, ∑ t, W s t * (v s - v t)^2 :=
    single_le_sum (f := fun s => ∑ t, W s t * (v s - v t)^2) (fun s _ => sum_nonneg (fun t _ => mul_nonneg (hW s t) (sq_nonneg _))) (mem_univ i)
  have hle := h₁.trans h₂
  rw [hz] at hle
  have hzero : W i j * (v i - v j)^2 = 0 :=
    le_antisymm hle (mul_nonneg (hW i j) (sq_nonneg _))
  have hs := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hij)
  nlinarith [hs]

theorem harmonic_component_eq
    (W : ι → ι → ℝ) (r : ℝ) (v : ι → ℝ)
    (hW : ∀ i j, 0 ≤ W i j)
    (hrow : ∀ i, ∑ j, W i j = r)
    (hcol : ∀ j, ∑ i, W i j = r)
    (harm : ∀ i, ∑ j, W i j * v j = r * v i)
    {i j : ι} (hconn : Relation.ReflTransGen
      (fun a b => 0 < W a b ∨ 0 < W b a) i j) :
    v i = v j := by
  induction hconn with
  | refl => rfl
  | tail hab h ih =>
    exact ih.trans (h.elim
      (harmonic_edge_eq W r v hW hrow hcol harm)
      (fun hba => (harmonic_edge_eq W r v hW hrow hcol harm hba).symm))

-- For arithmetic charging from a nonzero minor of order ell-1.
theorem high_count_bound
    {b q t ell h : ℕ} (_hb : 0 < b) (ht : 2 ≤ t)
    (hl : 2 ≤ ell) (hpos : 0 < h) (hceil : b*t < b+q)
    (hminor : (b+q)*(h-1) < b*(ell-1)) :
    2*h ≤ ell := by
  have hmul : b * (t * (h-1)) ≤ (b+q)*(h-1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hceil.le
  have htlt : b * (t * (h-1)) < b*(ell-1) := lt_of_le_of_lt hmul hminor
  have htlt' : t*(h-1) < ell-1 := by
    by_contra! hn
    exact (not_le_of_gt htlt) (Nat.mul_le_mul_left _ hn)
  have hm : 2*(h-1) ≤ t*(h-1) := Nat.mul_le_mul_right _ ht
  omega

theorem energy_charged
    {d ell h : ℕ} (hle : 2*h ≤ ell) : 2*d*h ≤ d*ell := by
  calc
    2*d*h = d*(2*h) := by ring
    _ ≤ d*ell := Nat.mul_le_mul_left d hle

end YeoRegular

#print axioms YeoRegular.harmonic_energy
#print axioms YeoRegular.harmonic_edge_eq
#print axioms YeoRegular.harmonic_component_eq
#print axioms YeoRegular.high_count_bound
#print axioms YeoRegular.energy_charged

