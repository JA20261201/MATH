import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! The finite q-ary Plotkin bound, counting actual differing coordinates
between ordered distinct word indices. Word indices need not be different
words when the asserted distance lower bound is zero. -/

namespace OAPlotkin
open scoped BigOperators
open Finset
variable {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α]

/-- Number of ordered pairs unequal at this single coordinate. -/
def unequalPairs (f : β → α) : ℕ :=
  ((univ : Finset (β × β)).filter fun z => f z.1 ≠ f z.2).card

/-- Per-coordinate collision lower bound from the actual symbol multiplicities. -/
theorem column_bound (f : β → α) :
    Fintype.card α * unequalPairs f ≤
      (Fintype.card α - 1) * Fintype.card β ^ 2 := by
  classical
  let h := Fintype.card α
  let m := Fintype.card β
  let E := (univ : Finset (β × β)).filter fun z => f z.1 = f z.2
  let c := fun a : α => ((univ : Finset β).filter fun b => f b = a).card
  have hm : (∑ a : α, c a) = m := by
    simpa [c,m] using (sum_card_fiberwise_eq_card_filter (univ : Finset β) (univ : Finset α) f)
  have hE : E.card = ∑ a : α, c a ^ 2 := by
    calc
      _ = ∑ a : α, (E.filter fun z => f z.1 = a).card :=
        card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ = _ := by
        apply sum_congr rfl
        intro a _
        have he : E.filter (fun z => f z.1 = a) =
            ((univ : Finset β).filter fun b => f b = a) ×ˢ
              ((univ : Finset β).filter fun b => f b = a) := by
          ext z
          simp only [E,mem_filter,mem_univ,true_and,mem_product]
          exact ⟨fun ⟨hh,hh'⟩ => ⟨hh',hh.symm.trans hh'⟩,
            fun ⟨hh,hh'⟩ => ⟨hh.trans hh'.symm,hh⟩⟩
        rw [he,card_product,pow_two]
  have hsq : m^2 ≤ h * E.card := by
    simpa [hm,← hE,h] using
      (sum_mul_sq_le_sq_mul_sq (R := ℕ) (univ : Finset α) 1 c)
  have ht : E.card + unequalPairs f = m^2 := by
    simpa [E, unequalPairs,m,pow_two] using
      (card_filter_add_card_filter_not (s := (univ : Finset (β × β)))
        (fun z => f z.1 = f z.2))
  change h * unequalPairs f ≤ (h-1)*m^2
  by_cases hz : h = 0
  · simp [hz]
  have ha : h * E.card + h * unequalPairs f = h*m^2 := by rw [← Nat.mul_add,ht]
  have hb : (h-1)*m^2 + m^2 = h*m^2 := by
    calc
      _ = (h-1)*m^2 + 1*m^2 := by simp
      _ = (h-1+1)*m^2 := (Nat.add_mul _ _ _).symm
      _ = _ := by rw [show h-1+1=h by omega]
  omega

/-- Genuine finite Hamming distance. -/
def dist (word : β → ι → α) (x y : β) : ℕ :=
  ((univ : Finset ι).filter fun i => word x i ≠ word y i).card

omit [Fintype α] in
/-- Total distance counted first by ordered word pairs then by coordinates. -/
theorem total_distance_columns (word : β → ι → α) :
    (∑ z : β × β, dist word z.1 z.2) =
      ∑ i : ι, unequalPairs (fun x => word x i) := by
  classical
  simp only [dist, unequalPairs, Finset.card_filter]
  exact sum_comm

/-- The Plotkin bound for a finite indexed code; no artificial distance-count
assumptions beyond the actual pairwise Hamming distance. -/
theorem bound (word : β → ι → α) (D : ℕ)
    (hD : ∀ x y, x ≠ y → D ≤ (univ.filter (fun i => word x i ≠ word y i)).card) :
    Fintype.card α * D * Fintype.card β * (Fintype.card β - 1) ≤
      (Fintype.card α - 1) * Fintype.card ι * (Fintype.card β)^2 := by
  classical
  let m := Fintype.card β
  let h := Fintype.card α
  let n := Fintype.card ι
  let Z := (univ : Finset β).offDiag
  let total := ∑ z : β × β, dist word z.1 z.2
  have hZ : Z.card = m*(m-1) := by
    simp [Z,m,Nat.mul_sub_left_distrib]
  have hlo : D*m*(m-1) ≤ total := by
    rw [mul_assoc,← hZ,Nat.mul_comm]
    calc
      Z.card * D = ∑ _z ∈ Z, D := by simp
      _ ≤ ∑ z ∈ Z, dist word z.1 z.2 := sum_le_sum (fun z hz =>
        hD z.1 z.2 (mem_offDiag.mp hz).2.2)
      _ ≤ total := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hup : h*total ≤ (h-1)*n*m^2 := by
    rw [show total = ∑ i : ι, unequalPairs (fun x => word x i) from total_distance_columns word, mul_sum]
    calc
      _ ≤ ∑ _i : ι, (h-1)*m^2 := sum_le_sum (fun i _ => column_bound (fun x => word x i))
      _ = _ := by simp [n]; ring
  change h*D*m*(m-1) ≤ (h-1)*n*m^2
  calc
    _ = h*(D*m*(m-1)) := by ring
    _ ≤ h*total := Nat.mul_le_mul_left h hlo
    _ ≤ _ := hup

/-- Rearranged integral multiplicity bound in the positive-gap regime. -/
theorem bound_gap (word : β → ι → α) (D : ℕ)
    (hD : ∀ x y, x ≠ y → D ≤ (univ.filter (fun i => word x i ≠ word y i)).card)
    (hgap : (Fintype.card α - 1) * Fintype.card ι < Fintype.card α * D) :
    Fintype.card β *
      (Fintype.card α * D - (Fintype.card α - 1) * Fintype.card ι) ≤
      Fintype.card α * D := by
  let m := Fintype.card β
  let c := Fintype.card α * D
  let b := (Fintype.card α - 1) * Fintype.card ι
  change m*(c-b) ≤ c
  by_cases hz : m = 0
  · simp [hz]
  have pos : 0 < m := by omega
  have h := bound word D hD
  change c*m*(m-1) ≤ b*m^2 at h
  have he : m*(c*(m-1)) ≤ m*(b*m) := by
    calc
      _ = c*m*(m-1) := by ring
      _ ≤ b*m^2 := h
      _ = _ := by ring
  have hh := Nat.le_of_mul_le_mul_left he pos
  have h1 : c*(m-1)+c = c*m := by
    rw [← Nat.mul_succ, show (m-1).succ=m by omega]
  have hb : b ≤ c := Nat.le_of_lt hgap
  have h2 : m*(c-b)+b*m = c*m := by
    rw [Nat.mul_comm m (c-b),← Nat.add_mul,Nat.sub_add_cancel hb]
  omega

end OAPlotkin

#print axioms OAPlotkin.column_bound
#print axioms OAPlotkin.total_distance_columns
#print axioms OAPlotkin.bound
#print axioms OAPlotkin.bound_gap
