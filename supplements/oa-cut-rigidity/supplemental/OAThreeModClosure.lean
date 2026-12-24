import OAThree
import ModThreeRigidity
import OAEnergyThree
noncomputable section
open scoped BigOperators
open OAGeneralCuts OAGeneralRigidity Finset
namespace OAThreeMod
universe u
variable {α : Type u} {k : ℕ}
theorem sparse_rank_lower_of_cut [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] (D : ProjectionInjective T) {m d Q : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0)
    (hed : m ∣ d) (hq : m*d^2 ∣ Q) (B R : Word k α → ℤ) (V : Tensor k α)
    (hc : (Finset.univ.filter (fun w : Word k α => R w ≠ 0)).card ≤ 3)
    (hs : ∀ w, R w ≠ 0 → ModErrors.Sign (R w))
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
        ((d*Q : ℤ) : ℂ) * (B w : ℂ))
    (c : Cut k) (hg : ModThreeRigidity.NoPath (intFlat c T R)) :
    ∀ r, CPAtMost V r → Fintype.card (Code T) ≤ r := by
  classical
  let CR := intFlat c T R
  let CB := intFlat c T B
  let S : Matrix (Code T) (Code T) ℤ := d • 1 + CR + (d*Q) • CB
  have hS : S.det ≠ 0 := ModThreeRigidity.det_ne_zero hm hd hed hq CR CB
    ((local_card_le_global D R c).trans hc)
    (fun i j h => hs _ h)
    hg
  have hM : (Int.castRingHom ℂ).mapMatrix S = (d:ℂ) • flat c T V := by
    funext i j
    change (S i j : ℂ) = (d:ℂ) * V (mix c.val true i.val j.val)
    rw [hV]
    have hid := congrFun (congrFun (flat_indicator D c) i) j
    change indicator T (mix c.val true i.val j.val) = (1 : Matrix (Code T) (Code T) ℂ) i j at hid
    rw [hid]
    simp only [S, Matrix.add_apply, Matrix.smul_apply]
    by_cases hij : i = j <;> simp [CR,CB,intFlat,smul_eq_mul, Matrix.one_apply, hij]
  have hdet : (flat c T V).det ≠ 0 := by
    intro h0
    have hn : (Int.castRingHom ℂ) S.det ≠ 0 := by
      change (S.det : ℂ) ≠ 0
      exact_mod_cast hS
    apply hn
    rw [RingHom.map_det, hM, Matrix.det_smul, h0, mul_zero]
  intro r h
  exact lower_of_det h T c hdet


/-- Geometric premise is separate from the arithmetic (so a new k=2 proof
can be plugged into exactly the same closure). -/
def HasGoodCuts [Fintype α] (T : Word k α → Prop) : Prop :=
  ∀ R : Word k α → ℤ, (univ.filter fun w => R w ≠ 0).card ≤ 3 →
    ∃ c : Cut k, ModThreeRigidity.NoPath (intFlat c T R)

theorem good_cuts_ge_three [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (hk : 3 ≤ k) (D : ProjectionInjective T) : HasGoodCuts T := by
  classical
  intro R cap
  exact OAThree.exists_good_cut hk D R cap

/-- Original, unscaled admissibility: complex array A, one shared integer
grid witness Z=dA, one arbitrary integer lifting tensor B, and one complex
error E. No cut-dependent witnesses are allowed. -/
def AdmissibleThree [Fintype α] (T : Word k α → Prop) (d Q : ℤ) (A : Tensor k α) : Prop :=
  ∃ (Z B : Word k α → ℤ) (E : Word k α → ℂ),
    (∀ w, (Z w : ℂ) = (d:ℂ) * A w) ∧
    (∀ w, A w = indicator T w + (Q:ℂ) * (B w:ℂ) + E w) ∧
    (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) < 4


theorem admissible_lower_of_geom [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (G : HasGoodCuts T)
    {m d Q : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0) (hed : m ∣ d) (hq : m*d^2 ∣ Q)
    (A : Tensor k α) (adm : AdmissibleThree T d Q A) {r : ℕ} (cp : CPAtMost A r) :
    Fintype.card (Code T) ≤ r := by
  classical
  obtain ⟨Z,B,E,grid,model,budget⟩ := adm
  let U : Word k α → ℤ := fun w => if T w then 1 else 0
  have Ucast (w : Word k α) : (U w : ℂ) = indicator T w := by
    by_cases h : T w <;> simp [U,indicator,h]
  let R : Word k α → ℤ := fun w => Z w - d * U w - d * Q * B w
  have hR : ∀ w, (R w : ℂ) = (d:ℂ) * E w :=
    OAEnergy.residual_integral d Q Z U B A E grid (by intro w; rw [Ucast]; exact model w)
  have hsmall := OAEnergyThree.energy_lt_four_of_budget R E d hR budget
  have hc := OAEnergyThree.small_support R hsmall
  obtain ⟨c,hgood⟩ := G R hc
  apply sparse_rank_lower_of_cut D hm hd hed hq B R A hc (OAEnergyThree.signed R hsmall) _ c hgood r cp
  intro w
  rw [model w, hR w]
  push_cast
  ring

theorem target_admissible_three [Fintype α] (T : Word k α → Prop) (d Q : ℤ) :
    AdmissibleThree T d Q (indicator T) := by
  classical
  refine ⟨fun w => if T w then d else 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
  · intro w; by_cases hw : T w <;> simp [indicator,hw]
  · intro w; simp
  · simp

theorem minimum_exact_partial_of_geom [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (G : HasGoodCuts T) {m d Q : ℤ}
    (hm : 2 ≤ m) (hd : d ≠ 0) (he : m ∣ d) (hq : m*d^2 ∣ Q) :
    (∃ A, AdmissibleThree T d Q A ∧ CPAtMost A (Fintype.card (Code T))) ∧
    ∀ A, AdmissibleThree T d Q A → ∀ r, CPAtMost A r → Fintype.card (Code T) ≤ r :=
  ⟨⟨indicator T, target_admissible_three T d Q, cp_upper_support T⟩,
    fun A h _ cp => admissible_lower_of_geom D G hm hd he hq A h cp⟩

/-- Fully checked three-error bound for all even orders 2k≥6. -/
theorem minimum_exact_partial [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (hk : 3 ≤ k) (D : ProjectionInjective T) {m d Q : ℤ}
    (hm : 2 ≤ m) (hd : d ≠ 0) (he : m ∣ d) (hq : m*d^2 ∣ Q) :
    (∃ A, AdmissibleThree T d Q A ∧ CPAtMost A (Fintype.card (Code T))) ∧
    ∀ A, AdmissibleThree T d Q A → ∀ r, CPAtMost A r → Fintype.card (Code T) ≤ r :=
  minimum_exact_partial_of_geom D (good_cuts_ge_three hk D) hm hd he hq

theorem minimum_exact_power [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (hk : 3 ≤ k) (H : IsFullOA T) {m : ℤ} (hm : 2 ≤ m) {b q : ℕ} (hb : 1 ≤ b) (hbq : 2*b < q) :
    (∃ A, AdmissibleThree T (m^b) (m^q) A ∧ CPAtMost A (Fintype.card α ^ k)) ∧
    ∀ A, AdmissibleThree T (m^b) (m^q) A → ∀ r, CPAtMost A r → Fintype.card α ^ k ≤ r := by
  rw [←card_code T H]
  apply minimum_exact_partial hk (determines H) hm
  · exact pow_ne_zero _ (by omega)
  · simpa using pow_dvd_pow m hb
  · simpa [pow_mul,pow_succ,mul_comm] using pow_dvd_pow m (show b*2+1 ≤ q by omega)

end OAThreeMod
#print axioms OAThreeMod.sparse_rank_lower_of_cut
#print axioms OAThreeMod.minimum_exact_partial
#print axioms OAThreeMod.minimum_exact_power
