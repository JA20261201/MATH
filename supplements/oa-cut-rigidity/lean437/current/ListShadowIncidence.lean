import ShadowFibers
import ShadowWeight
import PlotkinBound

/-! Exact Nat bounds for all-depth shadows, including bounded-multiplicity
shadows at fixed alphabet size. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k s t : ℕ} {α : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def weight2 (k s t : ℕ) : ℕ :=
  ((2*k-s)/2).choose t + ((2*k-s+1)/2).choose t

def listDist (k s t : ℕ) : ℕ := 2*k-s-2*t
def listGap (h k s t : ℕ) : ℕ :=
  h * listDist k s t - (h-1)*(k-t)
def listCap (h k s t : ℕ) : ℕ := h * listDist k s t / listGap h k s t

theorem surviving_count_shadow_multiple {T : Word k α → Prop}
    (H : StrongDistance T s) (hs : s+t < k) {x : Word k α} (hx : ¬T x) :
    weight2 k s t * (survivingCuts T x).card ≤ 2*(2*k).choose (k-t) := by
  classical
  have hl := surviving_weight_lower H (by omega) hx t
  have hu := shadow_multiple_inj (t:=t) H hs x
  rw [shadowMarks_card] at hu
  exact hl.trans (Nat.mul_le_mul_left _ hu)

theorem shadowRightList_plotkin [Fintype α] {T : Word k α → Prop}
    (H : StrongDistance T s) (x : Word k α) (Y : Finset P) (hY : Y.card = k-t)
    (hgap : 0 < listGap (Fintype.card α) k s t) :
    (shadowRightList T x t Y).card ≤ listCap (Fintype.card α) k s t := by
  classical
  let L := shadowRightList T x t Y
  let w : L → Y → α := fun c i => c.val i.val
  have hdist (a b : L) (hne : a ≠ b) :
      listDist k s t ≤ ((Finset.univ : Finset Y).filter (fun i => w a i ≠ w b i)).card := by
    have h := shadowRightList_distance H a.property b.property (fun e => hne (Subtype.ext e))
    have hcard : ((Finset.univ : Finset Y).filter (fun i => w a i ≠ w b i)).card =
        (Y \ agrees a.val b.val).card := by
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
    rw [hcard]
    exact h
  have hg : (Fintype.card α - 1) * Fintype.card Y <
      Fintype.card α * listDist k s t := by
    have hh := hgap
    unfold listGap at hh
    simpa [hY] using (Nat.sub_pos_iff_lt.mp hh)
  have hm := OAPlotkin.bound_gap w (listDist k s t) hdist hg
  unfold listCap
  apply (Nat.le_div_iff_mul_le hgap).mpr
  rw [Fintype.card_coe, Fintype.card_coe, hY] at hm
  exact hm

theorem surviving_count_list_shadow [Fintype α] {T : Word k α → Prop}
    (H : StrongDistance T s) (hs : s < k) {x : Word k α} (hx : ¬T x)
    (hgap : 0 < listGap (Fintype.card α) k s t) :
    weight2 k s t * (survivingCuts T x).card ≤
      2*(2*k).choose (k-t)*listCap (Fintype.card α) k s t := by
  classical
  have hl := surviving_weight_lower H hs hx t
  have hu := shadowMarks_card_of_listBound H hs x t (listCap (Fintype.card α) k s t)
    (fun Y hY => shadowRightList_plotkin H x Y hY hgap)
  rw [shadowMarks_card] at hu
  calc
    _ ≤ _ := hl
    _ ≤ 2*((2*k).choose (k-t)*listCap (Fintype.card α) k s t) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

end
end OAGeneralCuts

#print axioms OAGeneralCuts.surviving_count_shadow_multiple
#print axioms OAGeneralCuts.shadowRightList_plotkin
#print axioms OAGeneralCuts.surviving_count_list_shadow
