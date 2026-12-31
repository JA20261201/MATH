import Cycle16SmithCoordinates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-! Cardinal form of the concrete Smith transfer, including a uniform
divisibility threshold. Uses exactly the project's pinned Mathlib. -/
namespace Cycle16.SmithCard
open Cycle15.SmithPower Cycle15.SmithGram Cycle16.SmithCoordinates
open scoped BigOperators

variable {n : Nat} {C : ZMap (Fin n) (Fin n)}

/-- The number of torsion classes is exactly the product of the positive
diagonal entries, even when the whole cokernel has positive free rank. -/
theorem torsion_order (S : DiagonalCert C) :
    Nat.card (Torsion C) = ∏ i : Slots S.s, S.s i.val := by
  classical
  let e : Torsion C ≃ Digits S.s :=
    Equiv.ofBijective (fun q : Torsion C => readDigits S q.val)
      ⟨fun {_ _} h => torsion_read_injective S _ _ h, torsion_read_surjective S⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp [Digits, Fintype.card_pi]

/-- Numerical finite-product inequality, as opposed to just a function on
residue boxes. Neither determinant nor lattice covolume is postulated. -/
theorem spectrum_product_bound (B : Fin n → Fin n → Int) (d : Int) (p : Nat)
    (S : DiagonalCert (shift (matrixMap B) d)) (T : DiagonalCert (targetMap B d p)) :
    (∏ i : Slots S.s, S.s i.val / (S.s i.val).gcd (d.natAbs^(p+1))) ≤
      ∏ j : Slots T.s, T.s j.val := by
  classical
  let f : Box S.s (d.natAbs^(p+1)) → Digits T.s :=
    fun x => readDigits T (markedClass B d p S x).val
  have hi : Function.Injective f := fun {_ _} h => finite_digits_injective B d p S T _ _ h
  have ht := Fintype.card_le_of_injective f hi
  simpa only [Box, Digits, Fintype.card_pi, Fintype.card_fin] using ht

/-- Monotonicity in the divisor (valid without factoring D). -/
theorem reduced_order_dvd {N t D : Nat} (hN : 0 < N) (ht : N ∣ t) :
    N / N.gcd D ∣ t / t.gcd D := by
  apply cancel_common N D _ hN
  apply Nat.dvd_trans ht
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right t D
  refine ⟨b, ?_⟩
  calc
    D * (t / t.gcd D) = ((t.gcd D) * (t / t.gcd D)) * b := by
      conv_lhs => lhs; rw [hb]
      ac_rfl
    _ = t*b := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left t D)]

/-- The actual H selected source factors divisible by a common N give the
usual power lower bound for the torsion order of the matrix target. -/
theorem uniform_torsion_bound (B : Fin n → Fin n → Int) (d : Int) (p : Nat)
    (S : DiagonalCert (shift (matrixMap B) d)) (T : DiagonalCert (targetMap B d p))
    (N : Nat) (hN : 0 < N) (J : Finset (Slots S.s)) (hJ : ∀ i ∈ J, N ∣ S.s i.val) :
    (N / N.gcd (d.natAbs^(p+1))) ^ J.card ≤ Nat.card (Torsion (targetMap B d p)) := by
  classical
  let D := d.natAbs^(p+1)
  let r := fun i : Slots S.s => S.s i.val / (S.s i.val).gcd D
  have hr (i : Slots S.s) : 0 < r i := Nat.div_pos (Nat.gcd_le_left _ i.property)
    (Nat.gcd_pos_of_pos_left D i.property)
  calc
    _ = ∏ _i ∈ J, (N / N.gcd D) := by simp [D]
    _ ≤ ∏ i ∈ J, r i := Finset.prod_le_prod (fun i hi =>
      Nat.le_of_dvd (hr i) (reduced_order_dvd hN (hJ i hi)))
    _ ≤ ∏ i, r i := Finset.prod_le_prod_of_subset_of_one_le
      (Finset.subset_univ J) (fun i _ _ => hr i)
    _ ≤ _ := by rw [torsion_order T]; exact spectrum_product_bound B d p S T

#print axioms torsion_order
#print axioms spectrum_product_bound
#print axioms reduced_order_dvd
#print axioms uniform_torsion_bound
end Cycle16.SmithCard
