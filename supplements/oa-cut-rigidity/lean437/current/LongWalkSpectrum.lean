import LongWalk
import NoThreeWalkMatrix
import ListShadowSpectrum

noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity
namespace LongWalkSpectrum
universe u
variable {α : Type u} {k : ℕ}
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The selected cut gives an actual rank bound charged only to bad diagonal
sites whenever the long-join support budget holds. -/
theorem lower_no_walk [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(3*b+1) ∣ d*Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
      ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (r : ℕ) (hcp : CPAtMost V r)
    (hbudget : (HighDistanceSpectrum.offResidual T R).card^2 * 2^(2*k-longThreshold k) <
      (2*k).choose k) :
    Fintype.card (Code T) ≤ r + (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card := by
  classical
  let F := HighDistanceSpectrum.offResidual T R
  obtain ⟨I,hI,hgood⟩ := exists_no_long_join D F (longThreshold k) (by unfold longThreshold; omega) hbudget
  let c : Cut k := ⟨I,hI⟩
  let N : Matrix (Code T) (Code T) ℤ := fun i j => if i=j then 0 else intFlat c T R i j
  let a : Code T → ℤ := fun c => d + R c.val
  let K := intFlat c T B
  have ne_of_nonzero {i j : Code T} (h : N i j ≠ 0) : i ≠ j := by
    intro eq
    exact h (by simp [N,eq])
  have edge_of_nonzero {i j : Code T} (h : N i j ≠ 0) : mix I true i.val j.val ∈ F := by
    have ne := ne_of_nonzero h
    have hx := edge_off D hI i.property j.property (fun e => ne (Subtype.ext e))
    have hr : R (mix I true i.val j.val) ≠ 0 := by simpa [N,ne,intFlat,c] using h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hr⟩
  have hpath (i j l m : Code T) (hij : N i j ≠ 0) (hjl : N j l ≠ 0) : N l m = 0 := by
    by_contra hne
    apply no_three_walk D hI F hgood i.property j.property l.property m.property
    · exact fun e => ne_of_nonzero hij (Subtype.ext e)
    · exact fun e => ne_of_nonzero hjl (Subtype.ext e)
    · exact fun e => ne_of_nonzero hne (Subtype.ext e)
    · exact edge_of_nonzero hij
    · exact edge_of_nonzero hjl
    · exact edge_of_nonzero hne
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
  have hr := OASpectrumMatrix.no_three_walk_rank_lower b hp hp2 hW a N K hpath
  rw [heq, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (ne_of_gt hd)))] at hr
  have hrank := flat_rank_le hcp T c
  exact hr.trans (Nat.add_le_add_right hrank _)

/-- Exact finite spectrum at the minimum distance k+1, without requiring any
individual off-word to be invisible on any cut. -/
theorem exact_spectrum [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (hk : 3 ≤ k)
    {d Q p : ℤ} (b : ℕ)
    (hd : 0 < d) (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^(3*b+1) ∣ d*Q) (hm : 2*d ≤ p^(b+1))
    (j : ℕ) (hj : j ≤ Fintype.card (Code T))
    (hbudget : (j*d.natAbs^2)^2 * 2^(2*k-longThreshold k) < (2*k).choose k) :
    ListShadowSpectrum.ExactSpectrum T d Q j := by
  classical
  refine ⟨HighDistanceWitness.deletion_witness d Q j hj,?_⟩
  intro V B R hv hc
  by_contra! hE
  have he := HighDistanceSpectrum.count_energy (T:=T) R hd hm
  have hoff : (HighDistanceSpectrum.offResidual T R).card ≤ j*d.natAbs^2 := by omega
  have hb : (HighDistanceSpectrum.offResidual T R).card^2 * 2^(2*k-longThreshold k) <
      (2*k).choose k :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hoff 2)).trans_lt hbudget
  have hr := lower_no_walk D hk b hd hp hp2 hW B R V hv _ hc hb
  have hbad : j ≤ (HighDistanceSpectrum.badDiagonal T d (p^(b+1)) R).card := by omega
  have hL := Nat.mul_le_mul_left (d.natAbs^2) hbad
  rw [Nat.mul_comm _ j] at hL
  omega

end LongWalkSpectrum
#print axioms LongWalkSpectrum.lower_no_walk
#print axioms LongWalkSpectrum.exact_spectrum
