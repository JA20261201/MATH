import Mathlib.Algebra.Algebra.Rat
import PairRank
import GeneralEnergyLower
noncomputable section
set_option maxHeartbeats 700000
open scoped BigOperators Matrix
open OAGeneralCuts OAGeneralRigidity
namespace OAPairDimension
variable {k : ℕ} {α : Type} {r : ℕ}

def projected {T : Word k α → Prop} (c : Cut k)
    (f : Fin r → Fin (2*k) → α → ℂ) : Matrix (Code T) (Fin r) ℂ :=
  fun a t => ∏ i : Fin (2*k), if i ∈ c.val then f t i (a.val i) else 1

/-- The *same* CP decomposition supplies independent physical pair factors
spanning the true pair-space on every balanced cut of full rank. -/
theorem original_all_cuts {V : Tensor k α} (T : Word k α → Prop) [Fintype (Code T)]
    (cp : CPAtMost V r) (tight : ∀ c : Cut k, r ≤ (flat c T V).rank) :
    ∃ f : Fin r → Fin (2*k) → α → ℂ,
      (∀ w : Word k α, V w = ∑ t : Fin r, ∏ i : Fin (2*k), f t i (w i)) ∧
      ∀ c : Cut k, LinearIndependent ℂ ((projected (T:=T) c f).col) ∧
        LinearMap.range (flat c T V).mulVecLin =
          LinearMap.range (projected (T:=T) c f).mulVecLin ∧
        ∀ t : Fin r, ∃ b : Code T, ∀ i ∉ c.val, f t i (b.val i) ≠ 0 := by
  classical
  obtain ⟨f,hf⟩ := cp
  refine ⟨f,hf,?_⟩
  intro c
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
  have hx : Fintype.card (Fin r) ≤ (L*R).rank := by simpa only [← he, Fintype.card_fin] using tight c
  have hh := PairRank.saturated L R hx
  refine ⟨Matrix.mulVec_injective_iff.mp hh.1, ?_, ?_⟩
  · rw [he]
    exact hh.2.2
  · intro t
    obtain ⟨x,hx⟩ := hh.2.1 (fun _ => 1)
    have nz : ∃ b, R t b ≠ 0 := by
      by_contra! hz
      simpa [Matrix.mulVec,dotProduct,hz] using congrFun hx t
    obtain ⟨b,hb⟩ := nz
    refine ⟨b, fun i hi hzero => hb ?_⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hzero])
abbrev Dom (D : Finset (Fin (2*k))) (α : Type) := ↥D → α

def face (D : Finset (Fin (2*k))) (f : Fin r → Fin (2*k) → α → ℂ)
    (w : Dom D α) (t : Fin r) : ℂ :=
  ∏ i : Fin (2*k), if hi : i ∈ D then f t i (w ⟨i,hi⟩) else 1

def suffix (D : Finset (Fin (2*k))) (c : Cut k) (f : Fin r → Fin (2*k) → α → ℂ)
    (b : Word k α) (t : Fin r) : ℂ :=
  ∏ i : Fin (2*k), if i ∈ D ∧ i ∉ c.val then f t i (b i) else 1

def paste {D : Finset (Fin (2*k))} (c : Cut k) (a b : Word k α) : Dom D α :=
  fun i => mix c.val true a b i.val

theorem split_face {T : Word k α → Prop} {D : Finset (Fin (2*k))} (c : Cut k)
    (sub : c.val ⊆ D) (f : Fin r → Fin (2*k) → α → ℂ)
    (a : Code T) (b : Word k α) (t : Fin r) :
    face D f (paste c a.val b) t = projected c f a t * suffix D c f b t := by
  classical
  unfold face projected suffix
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ c.val
  · simp [hi, sub hi, paste, mix]
  · by_cases hd : i ∈ D <;> simp [hd,hi,paste,mix]

/-- Joint pair fiber space on precisely D (no padded coordinates). -/
def joint (V : Tensor k α) (T : Word k α → Prop) [Fintype (Code T)]
    (D : Finset (Fin (2*k))) : Submodule ℂ (Dom D α → ℂ) where
  carrier := {h | ∀ c : Cut k, c.val ⊆ D → ∀ b : Word k α,
    (fun a : Code T => h (paste c a.val b)) ∈ LinearMap.range (flat c T V).mulVecLin}
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' := fun hx hy c hc b => Submodule.add_mem _ (hx c hc b) (hy c hc b)
  smul_mem' := fun z _ hx c hc b => Submodule.smul_mem _ z (hx c hc b)

/-- Original ordinary CP model plus saturation of its balanced cuts,
without assuming the existence of independent joint products. -/
theorem dimension_complex [Fintype α] {V : Tensor k α} (T : Word k α → Prop)
    [Fintype (Code T)] (cp : CPAtMost V r) (tight : ∀ c : Cut k, r ≤ (flat c T V).rank)
    (D : Finset (Fin (2*k))) (c₀ : Cut k) (sub₀ : c₀.val ⊆ D) :
    r ≤ Module.finrank ℂ (joint V T D) := by
  classical
  obtain ⟨f,_,hall⟩ := original_all_cuts T cp tight
  let B : Matrix (Dom D α) (Fin r) ℂ := face D f
  have contained : ∀ t, B.col t ∈ joint V T D := by
    intro t c sub b
    rw [(hall c).2.1]
    let U := projected (T:=T) c f
    rw [Matrix.range_mulVecLin]
    have hc : U.col t ∈ Submodule.span ℂ (Set.range U.col) := Submodule.subset_span ⟨t,rfl⟩
    convert Submodule.smul_mem _ (suffix D c f b t) hc using 1
    funext a
    exact (split_face c sub f a b t).trans (mul_comm _ _)
  have hi : Function.Injective B.mulVec := by
    intro x y h
    funext t
    obtain ⟨b,hb⟩ := (hall c₀).2.2 t
    have hb' : suffix D c₀ f b.val t ≠ 0 := by
      unfold suffix
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      by_cases hh : i ∈ D ∧ i ∉ c₀.val
      · simp [hh,hb i hh.2]
      · simp [hh]
    let U := projected (T:=T) c₀ f
    have eqv : U.mulVec (fun j => suffix D c₀ f b.val j * x j) =
        U.mulVec (fun j => suffix D c₀ f b.val j * y j) := by
      funext a
      have u := congrFun h (paste c₀ a.val b.val)
      simpa only [B,Matrix.mulVec,dotProduct,split_face c₀ sub₀ f a b.val,mul_assoc,U] using u
    exact mul_left_cancel₀ hb' (congrFun (Matrix.mulVec_injective_iff.mpr (hall c₀).1 eqv) t)
  have li := Matrix.mulVec_injective_iff.mp hi
  have hs : Submodule.span ℂ (Set.range B.col) ≤ joint V T D :=
    Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩; exact contained t)
  have hcard := (linearIndependent_iff_card_le_finrank_span.mp li).trans (Submodule.finrank_mono hs)
  simpa only [Fintype.card_fin] using hcard
/-- Transfer to the rational stacked equations without postulating a
rational decomposition of a tensor whose CP factors may be complex. -/
theorem dimension_rational [Fintype α] {V : Tensor k α} (T : Word k α → Prop)
    [Fintype (Code T)] (cp : CPAtMost V r) (tight : ∀ c : Cut k, r ≤ (flat c T V).rank)
    (D : Finset (Fin (2*k))) (c₀ : Cut k) (sub₀ : c₀.val ⊆ D)
    {A : Type} [Fintype A] (C : Matrix A (Dom D α) ℚ)
    (sound : joint V T D ≤ LinearMap.ker (C.map (algebraMap ℚ ℂ)).mulVecLin) :
    r ≤ Module.finrank ℚ (LinearMap.ker C.mulVecLin) :=
  (dimension_complex T cp tight D c₀ sub₀).trans
    ((Submodule.finrank_mono sound).trans (PairRank.ker_descent (L := ℂ) C))

/-- From the integer residual model itself on nine words. No cut-rank or
independent-products premise. The common matched case has Q=d≥2. -/
theorem from_three_units [Fintype α] {V : Tensor k α} {T : Word k α → Prop}
    [Fintype (Code T)] (ht : ProjectionInjective T) (hn : Fintype.card (Code T) = 9)
    {d Q : ℤ} (hd : 0 < d) (hQ : 2 ≤ Q) (B R : Word k α → ℤ)
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w + (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (energy : OAEnergy.energy R ≤ 3) (cp : CPAtMost V 6)
    (D : Finset (Fin (2*k))) (c₀ : Cut k) (sub₀ : c₀.val ⊆ D) :
    6 ≤ Module.finrank ℂ (joint V T D) := by
  apply dimension_complex T cp _ D c₀ sub₀
  intro c
  have h := GeneralEnergyLower.flat_rank_add_energy ht c hd hQ B R V model
  omega

end OAPairDimension
#print axioms OAPairDimension.original_all_cuts
#print axioms OAPairDimension.dimension_complex

#print axioms OAPairDimension.from_three_units
#print axioms OAPairDimension.dimension_rational
