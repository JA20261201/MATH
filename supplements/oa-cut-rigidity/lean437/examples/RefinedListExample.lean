import RefinedListShadow
import Mathlib.Data.Nat.Prime.Int

namespace ListShadowSpectrum
open OAGeneralCuts OAGeneralRigidity

/-- Ternary supports of order 24, minimum Hamming distance 13: the refined
list shadow proves every rank-loss energy for d=Q=3. -/
theorem ternary_order24_grid3 {T : Word 12 (Fin 3) → Prop} [Fintype (Code T)]
    (H : StrongDistance T 11) (j : ℕ) (hj : j ≤ Fintype.card (Code T)) :
    ExactSpectrum T 3 3 j := by
  apply exact_spectrum_refined_list (p := 3) (e := 2) H 3 <;> first | assumption | exact Int.prime_three | decide

end ListShadowSpectrum

#print axioms ListShadowSpectrum.ternary_order24_grid3

namespace RefinedTernaryExample
open OAGeneralCuts OAGeneralRigidity
open Finset
/-- Repeated projective-line evaluations of two-dimensional ternary words.
Length 24, nine codewords, with distance exactly thirteen. -/
def evalWord (ab : Fin 3 × Fin 3) : Word 12 (Fin 3) := fun i =>
  if i.val < 11 then ab.1 else
  if i.val < 16 then ab.2 else
  if i.val < 20 then ab.1 + ab.2 else ab.1 + 2*ab.2

def support (w : Word 12 (Fin 3)) : Prop := ∃ ab, w = evalWord ab

theorem eval_injective : Function.Injective evalWord := by
  intro a b h
  apply Prod.ext
  · simpa [evalWord] using congrFun h 0
  · simpa [evalWord] using congrFun h ⟨11, by decide⟩

noncomputable instance : Fintype (Code support) := Fintype.ofFinite _

theorem support_card : Fintype.card (Code support) = 9 := by
  let f : Fin 3 × Fin 3 → Code support :=
    fun ab => ⟨evalWord ab,⟨ab,rfl⟩⟩
  have hinj : Function.Injective f := fun _ _ h => eval_injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨ab,h⟩ := c.property
    exact ⟨ab,Subtype.ext h.symm⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  simpa using hcard.symm

set_option maxRecDepth 10000 in
private theorem eval_disagree (a b : Fin 3 × Fin 3) (hne : a ≠ b) :
    ((univ : Finset (Fin 24)).filter (fun i => evalWord a i = evalWord b i)).card ≤ 11 := by
  revert a b
  decide

theorem support_distance : StrongDistance support 11 := by
  intro w v hw hv hne
  obtain ⟨a,rfl⟩ := hw
  obtain ⟨b,rfl⟩ := hv
  have eq : agrees (evalWord a) (evalWord b) =
      (univ : Finset (Fin 24)).filter (fun i => evalWord a i = evalWord b i) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact agrees_mem _ _ _
  rw [eq]
  exact eval_disagree a b (fun he => hne (congrArg evalWord he))

/-- The distance lower bound is attained at two different codewords. -/
theorem distance_attained :
    ∃ u v, support u ∧ support v ∧ u ≠ v ∧ (agrees u v).card = 11 := by
  refine ⟨evalWord (0,0),evalWord (0,1),⟨(0,0),rfl⟩,⟨(0,1),rfl⟩,?_ ,?_⟩
  · intro h
    have he := eval_injective h
    exact (by decide : ((0,0) : Fin 3 × Fin 3) ≠ (0,1)) he
  · have eq : agrees (evalWord (0,0)) (evalWord (0,1)) =
        (univ : Finset (Fin 24)).filter (fun i => evalWord (0,0) i = evalWord (0,1) i) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact agrees_mem _ _ _
    rw [eq]
    decide

/-- Nine genuine codeword support points with exact energy 9j for every rank
loss 0≤j≤9, at matched d=Q=3. -/
theorem actual_spectrum (j : ℕ) (hj : j ≤ 9) :
    ListShadowSpectrum.ExactSpectrum support 3 3 j :=
  ListShadowSpectrum.ternary_order24_grid3 support_distance j (by simpa [support_card] using hj)

end RefinedTernaryExample

#print axioms RefinedTernaryExample.support_card
#print axioms RefinedTernaryExample.support_distance
#print axioms RefinedTernaryExample.distance_attained
#print axioms RefinedTernaryExample.actual_spectrum
namespace RefinedTernaryExample
open OAGeneralCuts
theorem old_list_test_not_enough : ∀ t : Fin 13,
    0 < listGap 3 12 11 t.val → 0 < weight2 12 11 t.val →
    ¬ 9*(2*(24 : ℕ).choose (12-t.val)*listCap 3 12 11 t.val) ≤
      weight2 12 11 t.val * (24 : ℕ).choose 12 := by decide
#print axioms old_list_test_not_enough
end RefinedTernaryExample
