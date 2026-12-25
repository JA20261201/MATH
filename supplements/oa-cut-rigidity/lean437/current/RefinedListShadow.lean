import ListShadowSpectrum
import RefinedPlotkin

/-! A two-region refinement of the finite-alphabet list-shadow theorem, using
the common number of mismatches with the off-word on the complement of the
shadow. Includes an actual CP rank-loss spectrum, not just a numeric cap. -/
namespace OAGeneralCuts
open scoped BigOperators
open Finset OAPlotkin
universe u
variable {k s t : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def refinedListGap (h k s t : ℕ) :=
  refinedGapNum h (k-t) (k+t) (2*k-s) t

def refinedListCap (h k s t : ℕ) :=
  refinedDen h (k+t)*(2*k-s) / refinedListGap h k s t

private theorem restricted_count (Y : Finset P) (a b : Word k A) :
    ((univ : Finset Y).filter (fun i => a i.val ≠ b i.val)).card =
      (Y \ agrees a b).card := by
  classical
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact Finset.mem_sdiff.mpr ⟨i.property,fun h => (Finset.mem_filter.mp hi).2
      ((agrees_mem _ _ _).mp h)⟩
  · intro i _ j _ he
    exact Subtype.ext he
  · intro i hi
    have hmem := Finset.mem_sdiff.mp hi
    exact ⟨⟨i,hmem.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hmem.2
      ((agrees_mem _ _ _).mpr h)⟩,rfl⟩

/-- Genuine candidate count using both regions, including degenerate one-word
lists. The gap is the exact scaled integer numerator. -/
theorem shadowRightList_refined_plotkin [Fintype A] {T : Word k A → Prop}
    (H : StrongDistance T s) (x : Word k A) (Y : Finset P) (hY : Y.card = k-t)
    (ht : t ≤ k) (hgap : 0 < refinedListGap (Fintype.card A) k s t) :
    (shadowRightList T x t Y).card ≤ refinedListCap (Fintype.card A) k s t := by
  classical
  let L := shadowRightList T x t Y
  let w : L → Y → A := fun c i => c.val i.val
  let v : L → (↥(Yᶜ)) → A := fun c i => c.val i.val
  let ref : ↥(Yᶜ) → A := fun i => x i.val
  have hD (a b : L) (hne : a ≠ b) : 2*k-s ≤ OAPlotkin.dist w a b + OAPlotkin.dist v a b := by
    have ha := (mem_shadowRightList.mp a.property).1
    have hb := (mem_shadowRightList.mp b.property).1
    have hh := H a.val b.val ha hb (fun e => hne (Subtype.ext e))
    change 2*k-s ≤ ((univ : Finset Y).filter (fun i => a.val i.val ≠ b.val i.val)).card +
      ((univ : Finset (↥(Yᶜ))).filter (fun i => a.val i.val ≠ b.val i.val)).card
    rw [restricted_count,restricted_count]
    have hd : Disjoint (Y \ agrees a.val b.val) (Yᶜ \ agrees a.val b.val) := by
      refine disjoint_left.mpr ?_
      intro i hi hj
      exact (mem_compl.mp (mem_sdiff.mp hj).1) (mem_sdiff.mp hi).1
    have he : (Y \ agrees a.val b.val) ∪ (Yᶜ \ agrees a.val b.val) =
        (agrees a.val b.val)ᶜ := by
      ext i
      simp only [mem_union,mem_sdiff,mem_compl]
      tauto
    rw [←card_union_of_disjoint hd,he,card_compl,Fintype.card_fin]
    omega
  have hw (a : L) : ((univ : Finset (↥(Yᶜ))).filter (fun i => v a i ≠ ref i)).card = t := by
    have hh := (mem_shadowRightList.mp a.property).2
    change ((univ : Finset (↥(Yᶜ))).filter (fun i => a.val i.val ≠ x i.val)).card = t
    rw [restricted_count]
    have he : Yᶜ \ agrees a.val x = (agrees x a.val)ᶜ \ Y := by
      ext i
      simp only [mem_sdiff,mem_compl,agrees_mem]
      tauto
    rw [he]
    exact hh
  have hN : (Yᶜ).card = k+t := by rw [card_compl,Fintype.card_fin,hY]; omega
  have hbound := OAPlotkin.two_region_bound_gap w v ref (2*k-s) t hD hw
  simp only [Fintype.card_coe,hY,hN] at hbound
  apply (Nat.le_div_iff_mul_le hgap).mpr
  exact hbound

/-- Two-region refined list shadows give a uniform balanced-cut incidence
bound for every off-word. -/
theorem surviving_count_refined_list [Fintype A] {T : Word k A → Prop}
    (H : StrongDistance T s) (hs : s < k) {x : Word k A} (hx : ¬T x)
    (ht : t ≤ k) (hgap : 0 < refinedListGap (Fintype.card A) k s t) :
    weight2 k s t * (survivingCuts T x).card ≤
      2*(2*k).choose (k-t)*refinedListCap (Fintype.card A) k s t := by
  classical
  have hl := surviving_weight_lower H hs hx t
  have hu := shadowMarks_card_of_listBound H hs x t (refinedListCap (Fintype.card A) k s t)
    (fun Y hY => shadowRightList_refined_plotkin H x Y hY ht hgap)
  rw [shadowMarks_card] at hu
  calc
    _ ≤ _ := hl
    _ ≤ 2*((2*k).choose (k-t)*refinedListCap (Fintype.card A) k s t) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

end
end OAGeneralCuts

namespace ListShadowSpectrum
open OAGeneralCuts OAGeneralRigidity
variable {k s : ℕ} {A : Type*}

noncomputable section
/-- Complete exact ordinary complex CP spectrum from the refined finite
alphabet incidence estimate, with actual attainment and lower bound. -/
theorem exact_spectrum_refined_list [Fintype A] {T : Word k A → Prop}
    [Fintype (Code T)] (H : StrongDistance T s) (t : ℕ) (hs : s < k) (ht : t ≤ k)
    (hgap : 0 < refinedListGap (Fintype.card A) k s t)
    {d Q p : ℤ} {e : ℕ}
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p) (hW : p^e ∣ d*Q) (hm : 2*d ≤ p^e)
    (hw : 0 < weight2 k s t)
    (hcut : d.natAbs^2 * (2*(2*k).choose (k-t)*refinedListCap (Fintype.card A) k s t) ≤
      weight2 k s t * (2*k).choose k)
    (j : ℕ) (hj : j ≤ Fintype.card (Code T)) :
    ExactSpectrum T d Q j :=
  spectrum_of_incidence (projectionInjective_of_strong H hs)
    (weight2 k s t) (2*(2*k).choose (k-t)*refinedListCap (Fintype.card A) k s t) hw
    (fun _ hx => surviving_count_refined_list H hs hx ht hgap)
    hd hp hp2 hW hm hcut j hj

end
end ListShadowSpectrum

#print axioms OAGeneralCuts.shadowRightList_refined_plotkin
#print axioms OAGeneralCuts.surviving_count_refined_list
#print axioms ListShadowSpectrum.exact_spectrum_refined_list
