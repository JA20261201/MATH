import LongWalkSpectrum
import LongJoinAverage
import NoThreeWalkAfterDeletion

/-! A long join can be charged one deleted codeword index instead of
discarding the entire cut. This supports arbitrarily many rank losses. -/
noncomputable section
open scoped BigOperators
open Finset OAGeneralCuts OAGeneralRigidity
namespace LongWalkSpectrum
universe u
variable {α : Type u} {k : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Actual shared codeword indices of long joins at this oriented cut. -/
def pruneRows (F : Finset (Word k α)) (T : Word k α → Prop)
    (m : ℕ) (I : Finset (Fin (2*k))) : Finset (Code T) := by
  classical
  exact (longPairs F T m I).attach.image fun z =>
    ⟨mix I true z.val.1 z.val.2, (Finset.mem_filter.mp z.property).2.2⟩

theorem pruneRows_card (F : Finset (Word k α)) (T : Word k α → Prop)
    (m : ℕ) (I : Finset (Fin (2*k))) :
    (pruneRows F T m I).card ≤ (longPairs F T m I).card := by
  classical
  unfold pruneRows
  exact Finset.card_image_le.trans (by simp)

theorem join_mem_pruneRows {F : Finset (Word k α)} {T : Word k α → Prop}
    {m : ℕ} {I : Finset (Fin (2*k))} {x y : Word k α}
    (hx : x ∈ F) (hy : y ∈ F) (hD : m ≤ (diffSites x y).card)
    (hT : T (mix I true x y)) :
    (⟨mix I true x y,hT⟩ : Code T) ∈ pruneRows F T m I := by
  classical
  let z : longPairs F T m I := ⟨(x,y),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hD,hT⟩⟩
  exact Finset.mem_image.mpr ⟨z,Finset.mem_attach _ _,rfl⟩

/-- The remaining graph has no directed walk of length three, since its
middle vertex would represent a removed long join. -/
theorem no_three_walk_pruned {T : Word k α → Prop} (D : ProjectionInjective T)
    (I : Finset (Fin (2*k))) (hI : I.card = k) (F : Finset (Word k α))
    (a b c e : Code T)
    (_ha : a ∉ pruneRows F T (longThreshold k) I)
    (hb : b ∉ pruneRows F T (longThreshold k) I)
    (hc : c ∉ pruneRows F T (longThreshold k) I)
    (_he : e ∉ pruneRows F T (longThreshold k) I)
    (hab : a ≠ b) (hbc : b ≠ c) (hce : c ≠ e)
    (hx : mix I true a.val b.val ∈ F)
    (hy : mix I true b.val c.val ∈ F)
    (hz : mix I true c.val e.val ∈ F) : False := by
  classical
  have h1 : mix I true (mix I true b.val c.val) (mix I true a.val b.val) = b.val := by
    funext i; by_cases hi : i ∈ I <;> simp [mix,hi]
  have h3 : mix I true (mix I true c.val e.val) (mix I true b.val c.val) = c.val := by
    funext i; by_cases hi : i ∈ I <;> simp [mix,hi]
  have hsym (x y : Word k α) : diffSites x y = diffSites y x := by
    ext i; simp [diffSites, ne_comm]
  rcases walk_long_pair D hI a.property b.property c.property e.property
      (fun he => hab (Subtype.ext he)) (fun he => hbc (Subtype.ext he)) (fun he => hce (Subtype.ext he))
    with h | h
  · rw [hsym] at h
    have hm := join_mem_pruneRows hy hx h (h1.symm ▸ b.property)
    have he : (⟨mix I true (mix I true b.val c.val) (mix I true a.val b.val),h1.symm ▸ b.property⟩ :
        Code T) = b := Subtype.ext h1
    exact hb (he ▸ hm)
  · rw [hsym] at h
    have hm := join_mem_pruneRows hz hy h (h3.symm ▸ c.property)
    have he : (⟨mix I true (mix I true c.val e.val) (mix I true b.val c.val),h3.symm ▸ c.property⟩ :
        Code T) = c := Subtype.ext h3
    exact hc (he ▸ hm)

/-- At every balanced cut the rank loss is bounded by the number of bad
diagonal sites plus the number of actual ordered long joins. -/
theorem lower_pruned_cut [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(3*b+1) ∣ d*Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (r : ℕ) (hcp : CPAtMost V r)
    (I : Finset (Fin (2*k))) (hI : I.card = k) :
    Fintype.card (Code T) ≤ r + (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card +
      (longPairs (HighDistanceSpectrum.offResidual T R) T (longThreshold k) I).card := by
  classical
  let F := HighDistanceSpectrum.offResidual T R
  let c : Cut k := ⟨I,hI⟩
  let N : Matrix (Code T) (Code T) ℤ := fun i j => if i=j then 0 else intFlat c T R i j
  let a : Code T → ℤ := fun c => d + R c.val
  let K := intFlat c T B
  let H := pruneRows F T (longThreshold k) I
  have ne_of_nonzero {i j : Code T} (h : N i j ≠ 0) : i ≠ j := by
    intro eq
    exact h (by simp [N,eq])
  have edge_of_nonzero {i j : Code T} (h : N i j ≠ 0) : mix I true i.val j.val ∈ F := by
    have ne := ne_of_nonzero h
    have hx := edge_off D hI i.property j.property (fun e => ne (Subtype.ext e))
    have hr : R (mix I true i.val j.val) ≠ 0 := by simpa [N,ne,intFlat,c] using h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hr⟩
  have hpath (i j l m : Code T) (hi : i ∉ H) (hj : j ∉ H) (hl : l ∉ H) (hm : m ∉ H)
      (hij : N i j ≠ 0) (hjl : N j l ≠ 0) : N l m = 0 := by
    by_contra hne
    exact no_three_walk_pruned D I hI F i j l m hi hj hl hm
      (ne_of_nonzero hij) (ne_of_nonzero hjl) (ne_of_nonzero hne)
      (edge_of_nonzero hij) (edge_of_nonzero hjl) (edge_of_nonzero hne)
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
  have hr := OASpectrumMatrix.no_three_walk_rank_lower_after_deletion b hp hp2 hW a N K H hpath
  rw [heq, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (ne_of_gt hd)))] at hr
  have hrank := flat_rank_le hcp T c
  have hcard := pruneRows_card F T (longThreshold k) I
  exact hr.trans (Nat.add_le_add (Nat.add_le_add_right hrank _) hcard)

/-- Averaging counts only actual joining pairs. The integer charge is the
cardinality of the join set at a minimizing balanced cut. -/
theorem lower_pruned_average [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(3*b+1) ∣ d*Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (r : ℕ) (hcp : CPAtMost V r) :
    ∃ l : ℕ, Fintype.card (Code T) ≤ r +
      (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card + l ∧
      (2*k).choose k * l ≤ 2^(2*k-longThreshold k) *
        (HighDistanceSpectrum.offResidual T R).card *
        ((HighDistanceSpectrum.offResidual T R).card-1) := by
  classical
  let F := HighDistanceSpectrum.offResidual T R
  obtain ⟨I,hI,hcount⟩ := exists_bounded_long_pairs D F (longThreshold k)
    (by unfold longThreshold; omega) (by unfold longThreshold; omega)
  exact ⟨(longPairs F T (longThreshold k) I).card,
    lower_pruned_cut D b hd hp hp2 hW B R V hV r hcp I hI,hcount⟩

end LongWalkSpectrum
#print axioms LongWalkSpectrum.pruneRows_card
#print axioms LongWalkSpectrum.no_three_walk_pruned
#print axioms LongWalkSpectrum.lower_pruned_cut

#print axioms LongWalkSpectrum.lower_pruned_average
