import HighDistance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Averaging over actual balanced projections of a finite code. All weights
and cross-multiplied inequalities in this module are exact natural numbers.
The cut is selected for the specified residual; uniform choice for all
residuals is neither needed nor claimed. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k s : ℕ} {A : Type u}
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- The actual selected minor samples the tensor at mixed row/column words. -/
theorem survives_iff_mixed {T : Word k A → Prop} {x : Word k A}
    {I : Finset (Fin (2*k))} :
    Survives T x I ↔ ∃ u v, T u ∧ T v ∧ x = mix I true u v := by
  classical
  constructor
  · rintro ⟨u,v,hu,hv,huI,hvI⟩
    refine ⟨u,v,hu,hv,?_⟩
    funext i
    by_cases hi : i ∈ I
    · simpa [mix,hi] using huI i hi
    · simpa [mix,hi] using hvI i (by simp [hi])
  · rintro ⟨u,v,hu,hv,rfl⟩
    refine ⟨u,v,hu,hv,?_,?_⟩
    · intro i hi; simp [mix,hi]
    · intro i hi
      have hn : i ∉ I := (mem_sdiff.mp hi).2
      simp [mix,hn]

/-- Integer-weighted incidence load on a cut, in full tensor coordinates.
Taking weight 1 counts cells, taking weight (Int.natAbs (R x))² counts energy. -/
def capturedLoad (T : Word k A → Prop) (F : Finset (Word k A))
    (weight : Word k A → ℕ) (I : Finset (Fin (2*k))) : ℕ :=
  ∑ x ∈ F, if Survives T x I then weight x else 0

theorem exists_cut_capturedLoad (T : Word k A → Prop) (H : StrongDistance T s)
    (hs : 2*s < k) (F : Finset (Word k A)) (hoff : ∀ x ∈ F, ¬T x)
    (weight : Word k A → ℕ) :
    ∃ I : Finset (Fin (2*k)), I.card = k ∧
      (2*k).choose k * capturedLoad T F weight I ≤
        (2*s.choose (s/2)) * ∑ x ∈ F, weight x := by
  classical
  let cuts := (univ : Finset (Fin (2*k))).powersetCard k
  let B := 2*s.choose (s/2)
  have hsize : cuts.card = (2*k).choose k := by simp [cuts]
  have hpos : cuts.Nonempty := by
    have hcap : k ≤ (univ : Finset (Fin (2*k))).card := by simp; omega
    obtain ⟨I,hI,hcard⟩ := exists_subset_card_eq hcap
    exact ⟨I,mem_powersetCard.mpr ⟨hI,hcard⟩⟩
  obtain ⟨I,hI,hmin⟩ := exists_min_image cuts (capturedLoad T F weight) hpos
  refine ⟨I,(mem_powersetCard.mp hI).2,?_⟩
  have byWord (x : Word k A) (hx : x ∈ F) :
      (∑ J ∈ cuts, if Survives T x J then weight x else 0) ≤ B * weight x := by
    calc
      _ = (cuts.filter (Survives T x)).card * weight x := by
        rw [← sum_filter]; simp
      _ ≤ _ := Nat.mul_le_mul_right _ (surviving_count_bound H hs (hoff x hx))
  calc
    (2*k).choose k * capturedLoad T F weight I =
        ∑ _J ∈ cuts, capturedLoad T F weight I := by simp [hsize]
    _ ≤ ∑ J ∈ cuts, capturedLoad T F weight J :=
      sum_le_sum fun J hJ => hmin J hJ
    _ = ∑ x ∈ F, ∑ J ∈ cuts, if Survives T x J then weight x else 0 := by
      unfold capturedLoad
      rw [sum_comm]
    _ ≤ ∑ x ∈ F, B * weight x := sum_le_sum byWord
    _ = _ := by simp only [B, Finset.mul_sum]

/-- Count in particular the nonzero off-code *tensor coordinates* that enter
the chosen minor, not all off-support entries irrespective of the cut. -/
theorem exists_cut_residual_count [Fintype A] (T : Word k A → Prop)
    (H : StrongDistance T s) (hs : 2*s < k) (R : Word k A → ℤ) :
    let F := (univ : Finset (Word k A)).filter fun x => ¬T x ∧ R x ≠ 0
    ∃ I : Finset (Fin (2*k)), I.card = k ∧
      (F.filter (Survives T · I)).card ≤
        ((2*s.choose (s/2)) * F.card) / (2*k).choose k := by
  classical
  let F := (univ : Finset (Word k A)).filter fun x => ¬T x ∧ R x ≠ 0
  have hoff : ∀ x ∈ F, ¬T x := fun _ hx => (mem_filter.mp hx).2.1
  obtain ⟨I,hI,hle⟩ := exists_cut_capturedLoad T H hs F hoff (fun _ => 1)
  refine ⟨I,hI,?_⟩
  have hc : capturedLoad T F (fun _ => 1) I = (F.filter (Survives T · I)).card := by
    unfold capturedLoad
    rw [← sum_filter]; simp
  have pos : 0 < (2*k).choose k := Nat.choose_pos (by omega)
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [hc] at hle
  simpa [Nat.mul_comm] using hle

/-- Uniqueness of both endpoints follows from distance, not a separately
assumed injectivity condition. -/
theorem projectionInjective_of_strong {T : Word k A → Prop}
    (H : StrongDistance T s) (hs : s < k) : ProjectionInjective T := by
  intro x y hx hy I hI he
  by_contra hxy
  have le := endpoint_card (x := x) (w := y) he
  have hi := H x y hx hy hxy
  omega

/-- The counted tensor coordinates correspond bijectively to the nonzero
off-diagonal entries of the actual code-indexed minor. -/
theorem minor_off_count_eq [Fintype A] (T : Word k A → Prop)
    (D : ProjectionInjective T) (I : Finset (Fin (2*k))) (hI : I.card = k)
    (R : Word k A → ℤ) :
    ((univ : Finset (Word k A × Word k A)).filter (fun z =>
      T z.1 ∧ T z.2 ∧ z.1 ≠ z.2 ∧ R (mix I true z.1 z.2) ≠ 0)).card =
    (((univ : Finset (Word k A)).filter (fun x => ¬T x ∧ R x ≠ 0)).filter
      (Survives T · I)).card := by
  classical
  refine card_bij (fun z _ => mix I true z.1 z.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨h1,h2,hne,hR⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge_off D hI h1 h2 hne,hR⟩,
      survives_iff_mixed.mpr ⟨z.1,z.2,h1,h2,rfl⟩⟩
  · intro a ha b hb he
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    apply Prod.ext
    · apply D h1.1 h2.1 I hI
      intro i hi
      simpa [mix,hi] using congrFun he i
    · have hc : (univ \ I).card = k := by
        rw [card_sdiff_of_subset (subset_univ I),hI]; simp; omega
      apply D h1.2.1 h2.2.1 (univ \ I) hc
      intro i hi
      have hn := (mem_sdiff.mp hi).2
      simpa [mix,hn] using congrFun he i
  · intro x hx
    obtain ⟨hxF,hxS⟩ := mem_filter.mp hx
    obtain ⟨hxoff,hR⟩ := (mem_filter.mp hxF).2
    obtain ⟨u,v,hu,hv,hm⟩ := survives_iff_mixed.mp hxS
    have hne : u ≠ v := by
      rintro rfl
      have hxx : x = u := hm.trans (by funext i; simp [mix])
      exact hxoff (hxx ▸ hu)
    refine ⟨(u,v),mem_filter.mpr ⟨mem_univ _,hu,hv,hne,?_⟩,hm.symm⟩
    simpa only [← hm] using hR

theorem exists_cut_minor_off_count [Fintype A] (T : Word k A → Prop)
    (H : StrongDistance T s) (hs : 2*s < k) (R : Word k A → ℤ) :
    ∃ I : Finset (Fin (2*k)), I.card = k ∧
      ((univ : Finset (Word k A × Word k A)).filter (fun z =>
        T z.1 ∧ T z.2 ∧ z.1 ≠ z.2 ∧ R (mix I true z.1 z.2) ≠ 0)).card ≤
      (2*s.choose (s/2) * ((univ : Finset (Word k A)).filter
        (fun x => ¬T x ∧ R x ≠ 0)).card) / (2*k).choose k := by
  classical
  obtain ⟨I,hI,hle⟩ := exists_cut_residual_count T H hs R
  refine ⟨I,hI,?_⟩
  rw [minor_off_count_eq T (projectionInjective_of_strong H (by omega)) I hI R]
  exact hle

/-- The same estimate indexed exactly by the row/column subtype of codewords,
as in the actual flattening matrix. -/
theorem exists_cut_code_minor_off_count [Fintype A] (T : Word k A → Prop)
    [Fintype (Subtype T)] (H : StrongDistance T s) (hs : 2*s < k)
    (R : Word k A → ℤ) :
    ∃ I : Finset (Fin (2*k)), I.card = k ∧
      ((univ : Finset (Subtype T × Subtype T)).filter (fun z =>
        z.1 ≠ z.2 ∧ R (mix I true z.1.val z.2.val) ≠ 0)).card ≤
      (2*s.choose (s/2) * ((univ : Finset (Word k A)).filter
        (fun x => ¬T x ∧ R x ≠ 0)).card) / (2*k).choose k := by
  classical
  obtain ⟨I,hI,hle⟩ := exists_cut_minor_off_count T H hs R
  refine ⟨I,hI,le_trans ?_ hle⟩
  apply card_le_card_of_injOn (fun z : Subtype T × Subtype T => (z.1.val,z.2.val))
  · intro z hz
    have hn := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,z.1.property,z.2.property,
      (fun h => hn.1 (Subtype.ext h)),hn.2⟩
  · intro a _ b _ he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

end
end OAGeneralCuts

#print axioms OAGeneralCuts.survives_iff_mixed
#print axioms OAGeneralCuts.exists_cut_capturedLoad
#print axioms OAGeneralCuts.exists_cut_residual_count

#print axioms OAGeneralCuts.minor_off_count_eq
#print axioms OAGeneralCuts.exists_cut_minor_off_count

#print axioms OAGeneralCuts.exists_cut_code_minor_off_count
