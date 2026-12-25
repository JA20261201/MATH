import LongJoinPrune
import ShortCluster
import NoTwoWalkMatrix

/-! Intermediate modulus precision. Long-pair shared indices and split
short-center indices are both removed. No two-edge directed walk remains,
so the integer matrix transfer needs only two levels of p-divisibility. -/
noncomputable section
open scoped BigOperators
open Finset OAGeneralCuts OAGeneralRigidity
namespace LongWalkSpectrum
universe u
variable {α : Type u} {k : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Codeword indices with short-cluster markers on both sides of this cut. -/
def splitRows (F : Finset (Word k α)) (T : Word k α → Prop)
    (I : Finset (Fin (2*k))) [Fintype (Code T)] : Finset (Code T) :=
  univ.filter (fun w => splitCenter T F I w.val)

/-- Each charged short-center index is an actual split center of the
residual image, and its underlying word gives an injection. -/
theorem splitRows_card (F : Finset (Word k α)) (T : Word k α → Prop)
    (I : Finset (Fin (2*k))) [Fintype (Code T)] :
    (splitRows F T I).card ≤
      ((F.image (chosenShortCenter T)).filter (splitCenter T F I)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun w : Code T => w.val)
  · intro w hw
    have hs := (Finset.mem_filter.mp hw).2
    obtain ⟨i,j,hi,hj,hiI,hjI⟩ := hs
    obtain ⟨x,hx,hcenter,_⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,hx,hcenter⟩,
      ⟨i,j,hi,hj,hiI,hjI⟩⟩
  · intro u _ v _ he
    exact Subtype.ext he

/-- Every nonloop two-edge walk uses a deleted middle index. This remains
true when its outer endpoints coincide (a directed reciprocal pair). -/
theorem no_two_walk_pruned {T : Word k α → Prop} [Fintype (Code T)] (D : ProjectionInjective T)
    (I : Finset (Fin (2*k))) (hI : I.card = k) (F : Finset (Word k α))
    (a b c : Code T)
    (hb : b ∉ pruneRows F T (k/2+2) I ∪ splitRows F T I)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hx : mix I true a.val b.val ∈ F)
    (hy : mix I true b.val c.val ∈ F) : False := by
  classical
  let x := mix I true a.val b.val
  let y := mix I true b.val c.val
  have hjoin : mix I true y x = b.val := by
    funext i; by_cases hi : i ∈ I <;> simp [x,y,mix,hi]
  have hpath : Path T I x y := ⟨a.val,b.val,c.val,a.property,b.property,c.property,
    fun e => hab (Subtype.ext e),fun e => hbc (Subtype.ext e),rfl,rfl⟩
  by_cases hlong : (k/2+2) ≤ (diffSites x y).card
  · rw [diffSites_symm x y] at hlong
    have hin := join_mem_pruneRows hy hx hlong (hjoin.symm ▸ b.property)
    have he : (⟨mix I true y x,hjoin.symm ▸ b.property⟩ : Code T) = b :=
      Subtype.ext hjoin
    exact hb (Finset.mem_union_left _ (he ▸ hin))
  · have hshort : (diffSites x y).card < k/2+2 := by
      omega
    obtain ⟨w,hwx,hwy,hwxI,hwyI⟩ := path_short_center D hI hpath hshort
    have hI' : (Iᶜ).card = k := by rw [card_compl,Fintype.card_fin,hI]; omega
    have hw : w = b.val := by
      apply D hwx.1 b.property Iᶜ hI'
      intro i hi
      have hi' : i ∉ I := mem_compl.mp hi
      have hw' : x i = w i := by
        by_contra hne
        exact hi' (hwxI (mem_diffSites.mpr hne))
      calc
        w i = x i := hw'.symm
        _ = b.val i := by simp [x,mix,hi']
    subst w
    obtain ⟨hox,hoy⟩ := path_off D hI hpath
    obtain ⟨i,hi,hine⟩ := shortMarker_exists D hox hwx
    obtain ⟨j,hj,hjne⟩ := shortMarker_exists D hoy hwy
    have hsplit : splitCenter T F I b.val := by
      refine ⟨i,j,?_,?_,hwxI (mem_diffSites.mpr hine),
        mem_compl.mp (hwyI (mem_diffSites.mpr hjne))⟩
      · exact Finset.mem_filter.mpr ⟨mem_univ _,x,hx,chosenShortCenter_eq D hwx,hi⟩
      · exact Finset.mem_filter.mpr ⟨mem_univ _,y,hy,chosenShortCenter_eq D hwy,hj⟩
    exact hb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _,hsplit⟩))

/-- At any balanced cut, bad diagonal indices, actual long joins and
split short centers charge the loss at intermediate modulus precision. -/
theorem lower_medium_pruned_cut [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(2*b+1) ∣ d*Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (r : ℕ) (hcp : CPAtMost V r)
    (I : Finset (Fin (2*k))) (hI : I.card = k) :
    Fintype.card (Code T) ≤ r + (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card +
      (longPairs (HighDistanceSpectrum.offResidual T R) T (k/2+2) I).card +
      (((HighDistanceSpectrum.offResidual T R).image (chosenShortCenter T)).filter
        (splitCenter T (HighDistanceSpectrum.offResidual T R) I)).card := by
  classical
  let F := HighDistanceSpectrum.offResidual T R
  let c : Cut k := ⟨I,hI⟩
  let N : Matrix (Code T) (Code T) ℤ := fun i j => if i=j then 0 else intFlat c T R i j
  let a : Code T → ℤ := fun c => d + R c.val
  let K := intFlat c T B
  let H := pruneRows F T (k/2+2) I ∪ splitRows F T I
  have ne_of_nonzero {i j : Code T} (h : N i j ≠ 0) : i ≠ j := by
    intro eq
    exact h (by simp [N,eq])
  have edge_of_nonzero {i j : Code T} (h : N i j ≠ 0) : mix I true i.val j.val ∈ F := by
    have ne := ne_of_nonzero h
    have hx := edge_off D hI i.property j.property (fun e => ne (Subtype.ext e))
    have hr : R (mix I true i.val j.val) ≠ 0 := by simpa [N,ne,intFlat,c] using h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hr⟩
  have hpath (i j l : Code T) (_hi : i ∉ H) (hj : j ∉ H) (_hl : l ∉ H)
      (hij : N i j ≠ 0) : N j l = 0 := by
    by_contra hne
    exact no_two_walk_pruned D I hI F i j l hj
      (ne_of_nonzero hij) (ne_of_nonzero hne)
      (edge_of_nonzero hij) (edge_of_nonzero hne)
  have heq : (Matrix.diagonal a + N + (d*Q) • K).map (fun z : ℤ => (z : ℂ)) =
      (d : ℂ) • flat c T V := by
    ext i j
    change ((Matrix.diagonal a + N + (d*Q) • K) i j : ℂ) = (d:ℂ) * V (mix c.val true i.val j.val)
    rw [hV]
    have hid := congrFun (congrFun (flat_indicator D c) i) j
    change indicator T (mix c.val true i.val j.val) = (1 : Matrix (Code T) (Code T) ℂ) i j at hid
    rw [hid]
    simp only [Matrix.add_apply, Matrix.smul_apply]
    by_cases h : i = j
    · subst j
      have hmix : mix c.val true i.val i.val = i.val := by funext l; simp [mix]
      simp [a,K,N,intFlat,hmix]
    · simp [a,K,N,intFlat,h]
  have hr := OASpectrumMatrix.no_two_walk_rank_lower_after_deletion b hp hp2 hW a N K H hpath
  rw [heq, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (ne_of_gt hd)))] at hr
  have hrank := flat_rank_le hcp T c
  have hcard := pruneRows_card F T (k/2+2) I
  have hshort := splitRows_card F T I
  have hH := Finset.card_union_le (pruneRows F T (k/2+2) I) (splitRows F T I)
  have hb := hr.trans (Nat.add_le_add_right (Nat.add_le_add_right hrank _) _)
  change Fintype.card (Code T) ≤ r + (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card +
    H.card at hb
  change H.card ≤ _ at hH
  change Fintype.card (Code T) ≤ r + (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card +
    (longPairs F T (k/2+2) I).card + ((F.image (chosenShortCenter T)).filter (splitCenter T F I)).card
  omega

end LongWalkSpectrum

#print axioms LongWalkSpectrum.splitRows_card
#print axioms LongWalkSpectrum.no_two_walk_pruned
#print axioms LongWalkSpectrum.lower_medium_pruned_cut
