import CanonicalActualCoefficients
import CanonicalForbidden
import CanonicalPlacement
import CanonicalReverseNorm
import CanonicalGraphReverse

noncomputable section
open OAGeneralCuts OAGeneralRigidity OACanonicalCover OA9Third
open OACanonicalPairGraphIndex OACanonicalActualCoefficients OA9PairGraphStack OA9PaddedDimension
open OA9Third.TensorCleanGraph OA9Third.CertificateGraph
namespace OACanonicalThirdObstruction
set_option maxHeartbeats 1500000
set_option maxRecDepth 80000

def cleanGraphVal (c : Cut 2) (Q : ℤ) (B R : W → ℤ) (a t : Code TC)
    (ha : a ∈ good (T:=TC) c R) (ht : t ∉ good (T:=TC) c R) : ℚ :=
  let G := good (T:=TC) c R
  let L : G → Code TC := Subtype.val
  let H : {b // b ∉ G} → Code TC := Subtype.val
  let A := intFlat c TC B
  GraphCoefficient.coef Q (A.submatrix L L) (A.submatrix L H) ⟨a,ha⟩ ⟨t,ht⟩

private theorem change_cut (c c' : Cut 2) (eqn : c = c') (Q : ℤ) (B R : W → ℤ) (a t : Code TC)
    (ha : a ∈ good (T:=TC) c R) (ht : t ∉ good (T:=TC) c R)
    (hb : a ∈ good (T:=TC) c' R) (hs : t ∉ good (T:=TC) c' R) :
    cleanGraphVal c Q B R a t ha ht = cleanGraphVal c' Q B R a t hb hs := by
  subst c'
  rfl


theorem domain_cut : ∀ m : Fin 16, m.val ∈ [7,11,13,14,15] →
    ∃ c : Cut 2, c.val ⊆ domain m := by decide

/-- Genuine canonical ordinary CP lower bound, in the full shared grid model.
The p-adic precision hypothesis is exactly the written local obstruction's
strict comparison, while border closure and general OA relabeling are separate. -/
theorem no_six_from_grid (q : ℕ) (hq : 2 ≤ q) (d : ℤ) (hd : 0 < d)
    (p : ℕ) [Fact p.Prime] (hpd : (p:ℤ) ∣ d) (hpq : (p:ℤ) ∣ (q:ℤ))
    (gap : padicNorm p (q:ℚ)^2 < padicNorm p (d:ℚ))
    (Z B : W → ℤ) (V E : Tensor 2 (Fin 3))
    (grid : ∀ w, (Z w:ℂ) = (d:ℂ)*V w)
    (model : ∀ w, V w = indicator TC w + (q:ℂ)*(B w:ℂ) + E w)
    (budget : (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) < 4) :
    ¬ CPAtMost V 6 := by
  classical
  intro cp
  have hpm : 2 ≤ (p:ℤ) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have hqz : 2 ≤ (q:ℤ) := by exact_mod_cast hq
  have hdn : d ≠ 0 := ne_of_gt hd
  let U : W → ℤ := fun w => if TC w then 1 else 0
  have hu (w : W) : (U w:ℂ) = indicator TC w := by
    by_cases h : TC w <;> simp [U,indicator,h]
  let R := residual d (q:ℤ) Z B
  have hr : ∀ w, (R w:ℂ) = (d:ℂ)*E w := by
    apply OAEnergy.residual_integral d (q:ℤ) Z U B V E grid
    intro w
    rw [hu]
    simpa using model w
  have hmodel (w : W) : (d:ℂ)*V w = (d:ℂ)*indicator TC w + (R w:ℂ) +
      ((d*(q:ℤ):ℤ):ℂ)*(B w:ℂ) := by
    rw [model,hr]
    push_cast
    ring
  have low : OAEnergy.energy R ≤ 3 := by
    have h := OAEnergyThree.energy_lt_four_of_budget R E d hr budget
    omega
  obtain ⟨a,b,c,ab,bc,hs,h6,t,ht⟩ :=
    exists_certificate hpm hdn hpd hpq B R V hmodel cp low
  have hc := ht
  simp only [certSpec, certWith, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, and_assoc] at hc
  have hm : t.dom ∈ [7,11,13,14,15] := by simpa using hc.1
  have hm' : t.dom < 16 := by simp at hm; omega
  let m : Fin 16 := ⟨t.dom,hm'⟩
  obtain ⟨c₀,hc₀⟩ := domain_cut m hm
  let S := [a.val,b.val,c.val]
  let G := graphSpace m (q:ℤ) B R
  have dim : 6 ≤ Module.finrank ℚ G :=
    concrete_dimension m hd hqz p hpq Z B E V grid (by simpa using model) cp budget c₀ hc₀
  have qsmall : padicNorm p (q:ℚ) < 1 := by
    exact_mod_cast (padicNorm.int_lt_one_iff (p:=p) (q:ℤ)).mpr hpq
  have qne : (q:ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  apply certificate_rules_out_prolongation a b c t ht (q:ℚ) qne qsmall G dim
    (coeff m (q:ℤ) B R)
  · exact zero_outside m (q:ℤ) B R
  · intro P w z
    exact norm_coeff p m (q:ℤ) hpq B R P w z
  · intro P w z hdiff
    unfold coeff
    split
    · rename_i hp
      apply fibre_pairCoeff
      intro x h
      have e := placeIn_suffix m (toPair P hp.1) hp.2 w x
      change project (coordinate m (physicalCut (toPair P hp.1)) (decode w) x).val (m.val-P) = _ at e
      rw [h] at e
      exact hdiff e
    · rfl
  · intro h P hP hPD w hwdom hforb
    let P' := toPair P hP
    have hsub : (physicalCut P').val ⊆ domain m := sub_axes m P' hPD
    have hb : pairCode P' w ∉ good (T:=TC) (OA9PairGraphStack.opposite (physicalCut P')) R := by
      have hbad := (forbidden_iff_not_good R a b c hs P' w).mp hforb
      have hce : physicalCut (OACanonicalPairGraphIndex.opposite P') =
          OA9PairGraphStack.opposite (physicalCut P') := Subtype.ext (pairCode_complement P')
      simpa [hce] using hbad
    have he : coordinate m (physicalCut P') (decode w) (pairCode P' w) = w :=
      placeIn_eq m P' hPD w w hwdom rfl
    have hg := graph_pairCoeff m (q:ℤ) B R P' w hsub hb he h
    have hp : P ∈ pairs ∧ subset P m.val = true := ⟨hP,hPD⟩
    simp only [coeff,dite_eq_left hp]
    exact hg
  · intro P w z hP hPD hzsafe hwdom hforb hsame hrev
    let P' := toPair P hP
    have hce : physicalCut (OACanonicalPairGraphIndex.opposite P') =
        OA9PairGraphStack.opposite (physicalCut P') := Subtype.ext (pairCode_complement P')
    have hb' := (forbidden_iff_not_good R a b c hs P' w).mp hforb
    have hb : pairCode P' w ∉ good (T:=TC) (OA9PairGraphStack.opposite (physicalCut P')) R := by
      simpa only [hce] using hb'
    have hzdata := hzsafe
    simp only [safeWith,Bool.and_eq_true,beq_iff_eq] at hzdata
    have hallow := List.all_eq_true.mp hzdata.2 P hP
    have hgood' : pairCode P' z ∈ good (T:=TC) (physicalCut (OACanonicalPairGraphIndex.opposite P')) R := by
      by_contra hn
      have hforb' := (forbidden_iff_not_good R a b c hs P' z).mpr hn
      change forbiddenWith boundedSpec [a.val,b.val,c.val] P z.val = true at hforb'
      simp [hPD,hforb'] at hallow
    have hgood : pairCode P' z ∈ good (T:=TC) (OA9PairGraphStack.opposite (physicalCut P')) R := by
      simpa only [hce] using hgood'
    have he : coordinate m (physicalCut P') (decode w) (pairCode P' z) = z :=
      placeIn_eq m P' hPD w z hzdata.1 hsame
    have hinj : Function.Injective (coordinate m (physicalCut P') (decode w)) :=
      placeIn_inj m P' hPD w
    have eqC := pairCoeff_at m (q:ℤ) B R P' w z hb hgood he hinj
    have hS (r : Fin 81) (h : r ∈ [a,b,c]) : R (decode r) ≠ 0 := by
      apply (hs _).mpr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl <;> simp
    have hgap := OACanonicalGraphReverse.actual_graph_reverse q hq hpm hdn hpd hpq B R V hmodel cp low
      [a,b,c] hS P' w z hrev p hpq gap hgood' hb'
    unfold coeff
    rw [dite_eq_left ⟨hP,hPD⟩]
    change padicNorm p (q:ℚ) < padicNorm p (pairCoeff m (q:ℤ) B R P' w z)
    rw [eqC]
    change padicNorm p (q:ℚ) < padicNorm p (cleanGraphVal _ (q:ℤ) B R _ _ hgood hb)
    rw [← change_cut _ _ hce (q:ℤ) B R _ _ hgood' hb' hgood hb]
    exact hgap

#print axioms no_six_from_grid
end OACanonicalThirdObstruction
