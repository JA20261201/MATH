import ShadowBound

namespace OAGeneralCuts
open Finset
universe u
variable {k s : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A uniform incidence bound gives an averaged estimate on actual finite cut
incidences, for arbitrary nonnegative integral off-support weights. -/
theorem exists_cut_boundedLoad (T : Word k A → Prop) (a b : ℕ)
    (Hinc : ∀ x, ¬T x → a * (survivingCuts T x).card ≤ b)
    (F : Finset (Word k A)) (hoff : ∀ x ∈ F, ¬T x)
    (weight : Word k A → ℕ) :
    ∃ I : Finset P, I.card = k ∧
      a * (2*k).choose k * capturedLoad T F weight I ≤
        b * ∑ x ∈ F, weight x := by
  classical
  let cuts := (univ : Finset P).powersetCard k
  have hsize : cuts.card = (2*k).choose k := by simp [cuts]
  have hpos : cuts.Nonempty := by
    have hcap : k ≤ (univ : Finset P).card := by simp; omega
    obtain ⟨I,hI,hcard⟩ := exists_subset_card_eq hcap
    exact ⟨I,mem_powersetCard.mpr ⟨hI,hcard⟩⟩
  obtain ⟨I,hI,hmin⟩ := exists_min_image cuts (capturedLoad T F weight) hpos
  refine ⟨I,(mem_powersetCard.mp hI).2,?_⟩
  have hlim (x : Word k A) (hx : x ∈ F) :
      a * (∑ J ∈ cuts, if Survives T x J then weight x else 0) ≤ b * weight x := by
    rw [← sum_filter]
    simp only [sum_const_nat fun _ _ => rfl,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Hinc x (hoff x hx))
  have hav : (2*k).choose k * capturedLoad T F weight I ≤
       ∑ J ∈ cuts, capturedLoad T F weight J := by
    rw [← hsize, ← sum_const_nat (s := cuts) (f := fun _ => capturedLoad T F weight I)
      (fun _ _ => rfl)]
    exact sum_le_sum fun J hJ => hmin J hJ
  calc
    a * (2*k).choose k * capturedLoad T F weight I =
        a * ((2*k).choose k * capturedLoad T F weight I) := by simp [Nat.mul_assoc]
    _ ≤ a * (∑ J ∈ cuts, capturedLoad T F weight J) := Nat.mul_le_mul_left _ hav
    _ = ∑ x ∈ F, a * (∑ J ∈ cuts, if Survives T x J then weight x else 0) := by
      unfold capturedLoad
      rw [sum_comm, Finset.mul_sum]
    _ ≤ ∑ x ∈ F, b * weight x := sum_le_sum hlim
    _ = _ := by simp only [Finset.mul_sum]

/-- The same result in terms of the actual Code-indexed flattening
off-diagonal nonzero residual entries. This is the precise integer
inequality usable in the exact rank–energy theorem. -/
theorem exists_bounded_cut_code_minor_off_count [Fintype A] (T : Word k A → Prop)
    [Fintype (Subtype T)] (D : ProjectionInjective T) (a b : ℕ)
    (Hinc : ∀ x, ¬T x → a * (survivingCuts T x).card ≤ b)
    (R : Word k A → ℤ) :
    ∃ I : Finset P, I.card = k ∧
      a * (2*k).choose k *
        ((univ : Finset (Subtype T × Subtype T)).filter (fun z =>
          z.1 ≠ z.2 ∧ R (mix I true z.1.val z.2.val) ≠ 0)).card ≤
      b * ((univ : Finset (Word k A)).filter
        (fun x => ¬T x ∧ R x ≠ 0)).card := by
  classical
  let F := (univ : Finset (Word k A)).filter fun x => ¬T x ∧ R x ≠ 0
  have hoff : ∀ x ∈ F, ¬T x := fun _ hx => (mem_filter.mp hx).2.1
  obtain ⟨I,hI,hle⟩ := exists_cut_boundedLoad T a b Hinc F hoff (fun _ => 1)
  refine ⟨I,hI,?_⟩
  have hc : capturedLoad T F (fun _ => 1) I = (F.filter (Survives T · I)).card := by
    unfold capturedLoad
    rw [← sum_filter]; simp
  have hcmp :
      ((univ : Finset (Subtype T × Subtype T)).filter (fun z =>
        z.1 ≠ z.2 ∧ R (mix I true z.1.val z.2.val) ≠ 0)).card ≤
      (F.filter (Survives T · I)).card := by
    rw [← minor_off_count_eq T D I hI R]
    apply card_le_card_of_injOn (fun z : Subtype T × Subtype T => (z.1.val,z.2.val))
    · intro z hz
      have hn := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _,z.1.property,z.2.property,
        (fun h => hn.1 (Subtype.ext h)),hn.2⟩
    · intro a _ b _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  rw [hc] at hle
  have hmul := Nat.mul_le_mul_left (a*(2*k).choose k) hcmp
  exact hmul.trans (by simpa only [sum_const_nat (fun _ _ => rfl), Nat.mul_one] using hle)

/-- Apply the one-deletion shadow packing estimate to the actual selected
flattening. The denominators are kept as exact natural-number factors. -/
theorem exists_shadow_cut_code_minor_off_count [Fintype A] (T : Word k A → Prop)
    [Fintype (Subtype T)] (H : StrongDistance T s) (hs : s+1 < k)
    (R : Word k A → ℤ) :
    ∃ I : Finset P, I.card = k ∧
      (2*k-s) * (2*k).choose k *
        ((univ : Finset (Subtype T × Subtype T)).filter (fun z =>
          z.1 ≠ z.2 ∧ R (mix I true z.1.val z.2.val) ≠ 0)).card ≤
      2*(2*k).choose (k-1) * ((univ : Finset (Word k A)).filter
        (fun x => ¬T x ∧ R x ≠ 0)).card := by
  exact exists_bounded_cut_code_minor_off_count T (projectionInjective_of_strong H (by omega))
    (2*k-s) (2*(2*k).choose (k-1)) (fun _ hx => surviving_count_shadow_one H hs hx) R

/-- Also exploit the floor in the bound on each word's number of cuts. -/
theorem exists_shadow_cut_code_minor_off_count_floor [Fintype A] (T : Word k A → Prop)
    [Fintype (Subtype T)] (H : StrongDistance T s) (hs : s+1 < k)
    (R : Word k A → ℤ) :
    ∃ I : Finset P, I.card = k ∧
      ((univ : Finset (Subtype T × Subtype T)).filter (fun z =>
          z.1 ≠ z.2 ∧ R (mix I true z.1.val z.2.val) ≠ 0)).card ≤
      ((2*(2*k).choose (k-1))/(2*k-s)) * ((univ : Finset (Word k A)).filter
        (fun x => ¬T x ∧ R x ≠ 0)).card / (2*k).choose k := by
  classical
  have ha : 0 < 2*k-s := by omega
  let b := 2*(2*k).choose (k-1)/(2*k-s)
  have hin (x : Word k A) (hx : ¬T x) : 1 * (survivingCuts T x).card ≤ b := by
    rw [one_mul]
    exact (Nat.le_div_iff_mul_le ha).mpr (by
      simpa only [Nat.mul_comm] using surviving_count_shadow_one H hs hx)
  obtain ⟨I,hI,hle⟩ := exists_bounded_cut_code_minor_off_count T
    (projectionInjective_of_strong H (by omega)) 1 b hin R
  refine ⟨I,hI,?_⟩
  exact (Nat.le_div_iff_mul_le (Nat.choose_pos (by omega))).mpr (by
    simpa only [b,one_mul,Nat.mul_comm] using hle)

end
end OAGeneralCuts

#print axioms OAGeneralCuts.exists_cut_boundedLoad
#print axioms OAGeneralCuts.exists_bounded_cut_code_minor_off_count
#print axioms OAGeneralCuts.exists_shadow_cut_code_minor_off_count
#print axioms OAGeneralCuts.exists_shadow_cut_code_minor_off_count_floor
