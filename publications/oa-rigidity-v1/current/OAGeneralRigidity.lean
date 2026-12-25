import OAGeneralCuts
import ModErrors
import OAEnergy
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Complex.Basic
/-! End-to-end two-error rigidity in all even orders 2*k, k≥2,
for arbitrary finite alphabets, including partial arrays and composite bases. -/
noncomputable section
open scoped BigOperators
open OAGeneralCuts
namespace OAGeneralRigidity
universe u
variable {α : Type u} {k : ℕ}
abbrev Tensor (k : ℕ) (α : Type u) := Word k α → ℂ
abbrev Code (T : Word k α → Prop) := {x // T x}
abbrev Cut (k : ℕ) := {S : Finset (Fin (2*k)) // S.card = k}

private theorem some_cut (k : ℕ) : Nonempty (Cut k) := by
  have hcap : k ≤ (Finset.univ : Finset (Fin (2*k))).card := by simp; omega
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq hcap
  exact ⟨⟨S,hS⟩⟩

def IsFullOA (T : Word k α → Prop) : Prop :=
  ∀ c : Cut k, Function.Bijective
    (fun w : Code T => fun i : c.val => w.val i.val)

theorem determines {T : Word k α → Prop} (H : IsFullOA T) : ProjectionInjective T := by
  intro x y hx hy S hS hh
  have e : (⟨x,hx⟩ : Code T) = ⟨y,hy⟩ := (H ⟨S,hS⟩).injective (funext fun i => hh i.val i.property)
  exact congrArg Subtype.val e

theorem card_code [Fintype α] (T : Word k α → Prop) [Fintype (Code T)]
    (H : IsFullOA T) : Fintype.card (Code T) = Fintype.card α ^ k := by
  classical
  obtain ⟨c⟩ := some_cut k
  let e := Equiv.ofBijective _ (H c)
  simpa [Fintype.card_fun,c.property] using Fintype.card_congr e

theorem mix_injective_of_partial {T : Word k α → Prop} (D : ProjectionInjective T) (c : Cut k) :
    Function.Injective (fun v : Code T × Code T => mix c.val true v.1.val v.2.val) := by
  classical
  intro a b hab
  apply Prod.ext
  · apply Subtype.ext
    apply D a.1.property b.1.property c.val c.property
    intro i hi
    simpa [mix,hi] using congrFun hab i
  · let S := Finset.univ \ c.val
    have hS : S.card = k := by
      dsimp [S]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),c.property]
      simp; omega
    apply Subtype.ext
    apply D a.2.property b.2.property S hS
    intro i hi
    have h : i ∉ c.val := by simpa [S] using hi
    simpa [mix,h] using congrFun hab i

theorem not_all_paths {T : Word k α → Prop} (hk : 2 ≤ k) (D : ProjectionInjective T) (x y : Word k α) :
    ¬ ∀ c : Cut k, Path T c.val x y ∨ Path T c.val y x := by
  obtain ⟨S,hS,hn,hn'⟩ := exists_no_path hk D x y
  intro H
  exact (H ⟨S,hS⟩).elim hn hn'

/-- An ordinary CP decomposition (each term a product of 2k
univariate functions). This tests complex CP rank at most r. -/
def CPAtMost (V : Tensor k α) (r : ℕ) : Prop :=
  ∃ f : Fin r → Fin (2*k) → α → ℂ, ∀ w : Word k α,
    V w = ∑ t : Fin r, ∏ i : Fin (2*k), f t i (w i)

def flat (c : Cut k) (T : Word k α → Prop) (V : Tensor k α) :
    Matrix (Code T) (Code T) ℂ :=
  fun a b => V (mix c.val true a.val b.val)

/-- Every flattening is the product of two matrices with inner dimension r.
Balance and injectivity are not needed for this inequality. -/
theorem flat_rank_le {V : Tensor k α} {r : ℕ} (h : CPAtMost V r)
    (T : Word k α → Prop) [Fintype (Code T)] (c : Cut k) :
    (flat c T V).rank ≤ r := by
  classical
  obtain ⟨f,hf⟩ := h
  let L : Matrix (Code T) (Fin r) ℂ := fun a t =>
    ∏ i : Fin (2*k), if i ∈ c.val then f t i (a.val i) else 1
  let R : Matrix (Fin r) (Code T) ℂ := fun t b =>
    ∏ i : Fin (2*k), if i ∈ c.val then 1 else f t i (b.val i)
  have he : flat c T V = L * R := by
    funext a b
    change V (mix c.val true a.val b.val) = (L * R) a b
    rw [hf, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    change (∏ i : Fin (2*k), f t i (mix c.val true a.val b.val i)) =
      (∏ i : Fin (2*k), if i ∈ c.val then f t i (a.val i) else 1) *
      (∏ i : Fin (2*k), if i ∈ c.val then 1 else f t i (b.val i))
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ c.val <;> simp [mix, hi]
  rw [he]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using Matrix.rank_le_card_width L)

theorem lower_of_det {V : Tensor k α} {r : ℕ} (h : CPAtMost V r)
    (T : Word k α → Prop) [Fintype (Code T)] [DecidableEq (Code T)]
    (c : Cut k) (hd : (flat c T V).det ≠ 0) : Fintype.card (Code T) ≤ r := by
  have hu : IsUnit (flat c T V) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  rw [← Matrix.rank_of_isUnit _ hu]
  exact flat_rank_le h T c

def indicator (T : Word k α → Prop) : Tensor k α := by
  classical
  exact fun x => if T x then 1 else 0

theorem flat_indicator {T : Word k α → Prop} [DecidableEq (Code T)]
    (D : ProjectionInjective T) (c : Cut k) : flat c T (indicator T) = 1 := by
  classical
  funext a b
  by_cases eq : a = b
  · subst b
    have hmix : mix c.val true a.val a.val = a.val := by
      funext i
      simp [mix]
    simp [flat, indicator, hmix, a.property]
  · have ne : a.val ≠ b.val := fun h => eq (Subtype.ext h)
    have ho := edge_off D c.property a.property b.property ne
    simp [flat, indicator, ho, eq]

private theorem prod_delta [DecidableEq α] (w x : Word k α) :
    (∏ i : Fin (2*k), if w i = x i then (1 : ℂ) else 0) = (if w = x then 1 else 0) := by
  classical
  by_cases e : w = x
  · subst x; simp
  · have h : ∃ i, w i ≠ x i := by
      by_contra! hn
      exact e (funext hn)
    obtain ⟨i,hi⟩ := h
    rw [ite_eq_right e]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Explicit standard-basis CP decomposition, one atom per support point. -/
theorem cp_upper_support (T : Word k α → Prop) [Fintype (Code T)] :
    CPAtMost (indicator T) (Fintype.card (Code T)) := by
  classical
  let e := (Fintype.equivFin (Code T)).symm
  refine ⟨fun t i a => if (e t).val i = a then 1 else 0, ?_⟩
  intro w
  simp_rw [prod_delta]
  by_cases h : T w
  · let t := e.symm (⟨w,h⟩ : Code T)
    have et : (e t).val = w := by simp [t]
    have hw (k : Fin (Fintype.card (Code T))) (hne : k ≠ t) : (e k).val ≠ w := by
      intro he
      exact hne (e.injective (Subtype.ext (he.trans et.symm)))
    rw [Finset.sum_eq_single t]
    · simp [indicator, h, et]
    · intro k _ hk
      exact ite_eq_right (hw k hk)
    · simp
  · have hw (k : Fin (Fintype.card (Code T))) : (e k).val ≠ w := by
      intro he
      exact h (he ▸ (e k).property)
    simp [indicator, h, hw]

def Bad (T : Word k α → Prop) (R : Word k α → ℤ) (c : Cut k) : Prop :=
  ∃ x y : Word k α, R x ≠ 0 ∧ R y ≠ 0 ∧ x ≠ y ∧ Path T c.val x y

theorem exists_good_cut [Fintype α] (hk : 2 ≤ k) {T : Word k α → Prop}
    (D : ProjectionInjective T) (R : Word k α → ℤ)
    (hc : (Finset.univ.filter (fun w : Word k α => R w ≠ 0)).card ≤ 2) :
    ∃ c : Cut k, ¬ Bad T R c := by
  classical
  by_contra! hall
  obtain ⟨c0⟩ := some_cut k
  obtain ⟨x,y,hx,hy,hxy,_⟩ := hall c0
  let F := Finset.univ.filter (fun w : Word k α => R w ≠ 0)
  have hsub : ({x,y} : Finset (Word k α)) ⊆ F := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [F,hx,hy]
  have heq : ({x,y} : Finset (Word k α)) = F :=
    Finset.eq_of_subset_of_card_le hsub (by simpa [hxy, F] using hc)
  have either {z : Word k α} (hz : R z ≠ 0) : z = x ∨ z = y := by
    have hz' : z ∈ F := by simp [F,hz]
    rw [←heq] at hz'
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hz'
  apply not_all_paths hk D x y
  intro c
  obtain ⟨a,b,ha,hb,hab,hpath⟩ := hall c
  rcases either ha with rfl | rfl <;> rcases either hb with rfl | rfl
  · exact (hab rfl).elim
  · exact Or.inl hpath
  · exact Or.inr hpath
  · exact (hab rfl).elim

def intFlat (c : Cut k) (T : Word k α → Prop) (R : Word k α → ℤ) :
    Matrix (Code T) (Code T) ℤ := fun i j => R (mix c.val true i.val j.val)

theorem local_card_le_global [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] [DecidableEq (Code T)] (D : ProjectionInjective T)
    (R : Word k α → ℤ) (c : Cut k) :
    (ModErrors.support (intFlat c T R)).card ≤
       (Finset.univ.filter (fun w : Word k α => R w ≠ 0)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p : Code T × Code T => mix c.val true p.1.val p.2.val)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
  · exact (mix_injective_of_partial D c).injOn

theorem noPath_at_good_cut {T : Word k α → Prop} (D : ProjectionInjective T)
    (R : Word k α → ℤ) (c : Cut k) (h : ¬ Bad T R c) (i j k : Code T)
    (hij : intFlat c T R i j ≠ 0) (hjk : intFlat c T R j k ≠ 0)
    (hne : i ≠ j) (hne' : j ≠ k) :
    False := by
  let x := mix c.val true i.val j.val
  let y := mix c.val true j.val k.val
  have hxy : x ≠ y := by
    intro e
    have ep : (i,j) = (j,k) := mix_injective_of_partial D c e
    exact hne (congrArg Prod.fst ep)
  apply h
  refine ⟨x,y,hij,hjk,hxy, i.val, j.val, k.val, i.property,j.property,k.property, ?_,?_,rfl,rfl⟩
  · intro ee; exact hne (Subtype.ext ee)
  · intro ee; exact hne' (Subtype.ext ee)

theorem sparse_rank_lower [Fintype α] {T : Word k α → Prop}
    [Fintype (Code T)] (hk : 2 ≤ k) (D : ProjectionInjective T) {m d Q : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0)
    (hed : m ∣ d) (hq : m*d ∣ Q) (B R : Word k α → ℤ) (V : Tensor k α)
    (hc : (Finset.univ.filter (fun w : Word k α => R w ≠ 0)).card ≤ 2)
    (hs : ∀ w, R w ≠ 0 → ModErrors.Sign (R w))
    (hV : ∀ w, (d : ℂ) * V w = (d : ℂ) * indicator T w + (R w : ℂ) +
        ((d*Q : ℤ) : ℂ) * (B w : ℂ)) :
    ∀ r, CPAtMost V r → Fintype.card (Code T) ≤ r := by
  classical
  obtain ⟨c, hg⟩ := exists_good_cut hk D R hc
  let CR := intFlat c T R
  let CB := intFlat c T B
  let S : Matrix (Code T) (Code T) ℤ := d • 1 + CR + (d*Q) • CB
  have hS : S.det ≠ 0 := ModErrors.sparse_det_ne_zero hm hd hed hq CR CB
    ((local_card_le_global D R c).trans hc)
    (fun i j h => hs _ h)
    (fun i j k hij hjk hne hne' _ => noPath_at_good_cut D R c hg i j k hij hjk hne hne')
  have hm : (Int.castRingHom ℂ).mapMatrix S = (d:ℂ) • flat c T V := by
    funext i j
    change (S i j : ℂ) = (d:ℂ) * V (mix c.val true i.val j.val)
    rw [hV]
    have hid := congrFun (congrFun (flat_indicator D c) i) j
    change indicator T (mix c.val true i.val j.val) = (1 : Matrix (Code T) (Code T) ℂ) i j at hid
    rw [hid]
    simp only [S, Matrix.add_apply, Matrix.smul_apply]
    by_cases hij : i = j <;> simp [CR,CB,intFlat,Matrix.one_apply, hij]
  have hdet : (flat c T V).det ≠ 0 := by
    intro h0
    have hn : (Int.castRingHom ℂ) S.det ≠ 0 := by
      change (S.det : ℂ) ≠ 0
      exact_mod_cast hS
    apply hn
    rw [RingHom.map_det, hm, Matrix.det_smul, h0, mul_zero]
  intro r h
  exact lower_of_det h T c hdet

/-- Original, unscaled admissibility: complex array A, one shared integer
grid witness Z=dA, one arbitrary integer lifting tensor B, and one complex
error E. No cut-dependent witnesses are allowed. -/
def Admissible [Fintype α] (T : Word k α → Prop) (d Q : ℤ) (A : Tensor k α) : Prop :=
  ∃ (Z B : Word k α → ℤ) (E : Word k α → ℂ),
    (∀ w, (Z w : ℂ) = (d:ℂ) * A w) ∧
    (∀ w, A w = indicator T w + (Q:ℂ) * (B w:ℂ) + E w) ∧
    (d:ℝ)^2 * (∑ w, Complex.normSq (E w)) < 3

theorem admissible_lower [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (hk : 2 ≤ k) (D : ProjectionInjective T) {m d Q : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0) (hed : m ∣ d) (hq : m*d ∣ Q)
    (A : Tensor k α) (adm : Admissible T d Q A) {r : ℕ} (cp : CPAtMost A r) :
    Fintype.card (Code T) ≤ r := by
  classical
  obtain ⟨Z,B,E,grid,model,budget⟩ := adm
  let U : Word k α → ℤ := fun w => if T w then 1 else 0
  have Ucast (w : Word k α) : (U w : ℂ) = indicator T w := by
    by_cases h : T w <;> simp [U,indicator,h]
  let R : Word k α → ℤ := fun w => Z w - d * U w - d * Q * B w
  have hR : ∀ w, (R w : ℂ) = (d:ℂ) * E w :=
    OAEnergy.residual_integral d Q Z U B A E grid (by intro w; rw [Ucast]; exact model w)
  have hsmall := OAEnergy.energy_lt_three_of_budget R E d hR budget
  apply sparse_rank_lower hk D hm hd hed hq B R A (OAEnergy.small_support R hsmall)
    (OAEnergy.signed R hsmall) _ r cp
  intro w
  rw [model w, hR w]
  push_cast
  ring

theorem target_admissible [Fintype α] (T : Word k α → Prop) (d Q : ℤ) :
    Admissible T d Q (indicator T) := by
  classical
  refine ⟨fun w => if T w then d else 0, fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
  · intro w; by_cases hw : T w <;> simp [indicator,hw]
  · intro w; simp
  · simp

/-- Two-error rigidity, for partial pair-determining codes (no full OA or
nonempty alphabet assumptions): the attainable minimum is exactly |C|. -/
theorem minimum_exact_partial [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (hk : 2 ≤ k) (D : ProjectionInjective T) {m d Q : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0) (he : m ∣ d) (hq : m*d ∣ Q) :
    (∃ A, Admissible T d Q A ∧ CPAtMost A (Fintype.card (Code T))) ∧
    ∀ A, Admissible T d Q A → ∀ r, CPAtMost A r → Fintype.card (Code T) ≤ r :=
  ⟨⟨indicator T, target_admissible T d Q, cp_upper_support T⟩,
    fun A h _ cp => admissible_lower hk D hm hd he hq A h cp⟩


/-- Any integral base m≥2, including composite m. The full OA has n^k words. -/
theorem minimum_exact_power [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (hk : 2 ≤ k) (H : IsFullOA T) {m : ℤ} (hm : 2 ≤ m) {b q : ℕ} (hb : 1 ≤ b) (hbq : b < q) :
    (∃ A, Admissible T (m^b) (m^q) A ∧ CPAtMost A (Fintype.card α ^ k)) ∧
    ∀ A, Admissible T (m^b) (m^q) A → ∀ r, CPAtMost A r → Fintype.card α ^ k ≤ r := by
  rw [←card_code T H]
  apply minimum_exact_partial hk (determines H) hm
  · exact pow_ne_zero _ (by omega)
  · simpa using pow_dvd_pow m hb
  · simpa [pow_succ,mul_comm] using pow_dvd_pow m (show b+1 ≤ q by omega)


end OAGeneralRigidity
#print axioms OAGeneralRigidity.minimum_exact_partial
#print axioms OAGeneralRigidity.minimum_exact_power
