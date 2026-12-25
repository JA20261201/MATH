import MatchedMatrixLimitation

/-! Balanced-flattening limitation at matched grid and correction precision:
on every full index-one OA, a single off-code integer residual cell can
make all balanced flattenings lose exactly one rank, without asserting
any CP rank reduction. -/

namespace MatchedFullOALimitation
open scoped BigOperators Matrix
open Finset OAGeneralCuts OAGeneralRigidity MatchedMatrixLimitation
universe u
variable {α : Type u} {k : ℕ}
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def residual (x : Word k α) (y : Word k α) : ℤ := if y=x then 1 else 0

/-- Restore a single coordinate of every codeword carrying the new symbol,
and use these restored words as the divisible correction. -/
def correction (T : Word k α → Prop) (i0 : Fin (2*k)) (old new : α)
    (y : Word k α) : ℤ :=
  if y i0 = old ∧ T (Function.update y i0 new) then 1 else 0

def perturbed (T : Word k α → Prop) (w0 : Word k α) (i0 : Fin (2*k))
    (z : α) (d : ℤ) : Tensor k α :=
  fun w => indicator T w + (d:ℂ)*(correction T i0 (w0 i0) z w:ℂ) +
    (d:ℂ)⁻¹*(residual (Function.update w0 i0 z) w:ℂ)

theorem rank_oriented [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (H : IsFullOA T) (w0 : Code T) (i0 : Fin (2*k)) (z : α)
    (hz : z ≠ w0.val i0) (d : ℤ) (hd : d ≠ 0) (c : Cut k) (hi0 : i0 ∈ c.val) :
    (flat c T (perturbed T w0.val i0 z d)).rank = Fintype.card (Code T)-1 := by
  classical
  let x := Function.update w0.val i0 z
  let D := determines H
  obtain ⟨a,ha⟩ := (H c).surjective (fun i : c.val => x i.val)
  have haI (i : Fin (2*k)) (hi : i ∈ c.val) : a.val i = x i :=
    congrFun ha ⟨i,hi⟩
  have hne : a ≠ w0 := by
    intro he
    apply hz
    have hv := haI i0 hi0
    simp [he,x] at hv
    exact hv.symm
  have hx : mix c.val true a.val w0.val = x := by
    funext i
    by_cases hi : i ∈ c.val
    · simp [mix,hi,haI i hi]
    · have hn : i ≠ i0 := fun he => hi (he.symm ▸ hi0)
      simp [mix,hi,x,Function.update_of_ne hn]
  let B := correction T i0 (w0.val i0) z
  let K : Matrix (Code T) (Code T) ℂ := fun u v => (B (mix c.val true u.val v.val):ℂ)
  have hsupport (u v : Code T) (hh : K u v ≠ 0) :
      u.val i0 = w0.val i0 ∧ v.val i0 = z := by
    have hcond : (mix c.val true u.val v.val) i0=w0.val i0 ∧
        T (Function.update (mix c.val true u.val v.val) i0 z) := by
      by_contra hn
      apply hh
      simp [K,B,correction,hn]
    have hu : u.val i0=w0.val i0 := by simpa [mix,hi0] using hcond.1
    have hIc : (c.valᶜ).card = k := by rw [card_compl,Fintype.card_fin,c.property]; omega
    have hv : Function.update (mix c.val true u.val v.val) i0 z = v.val := by
      apply D hcond.2 v.property c.valᶜ hIc
      intro i hi
      have hn : i ≠ i0 := fun he => (mem_compl.mp hi) (he.symm ▸ hi0)
      simp [mix,mem_compl.mp hi,Function.update_of_ne hn]
    have hh' := congrFun hv i0
    exact ⟨hu,by simpa using hh'.symm⟩
  have hK : K*K=0 := by
    ext u v
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases he : K u j = 0
    · simp [he]
    · have hh : K j v = 0 := by
        by_contra hn
        exact hz ((hsupport u j he).2.symm.trans (hsupport j v hn).1)
      simp [hh]
  have hentry : K w0 a=1 := by
    have hrestore : Function.update (mix c.val true w0.val a.val) i0 z = a.val := by
      funext i
      by_cases hi : i=i0
      · subst i
        have hh := haI i0 hi0
        simpa [x] using hh.symm
      · by_cases hI : i ∈ c.val
        · have hh := haI i hI
          have he : a.val i=w0.val i := by simpa [x,Function.update_of_ne hi] using hh
          simp [Function.update_of_ne hi,mix,hI,he]
        · simp [Function.update_of_ne hi,mix,hI]
    simp [K,B,correction,mix,hi0,hrestore,a.property]
  have hR (u v : Code T) :
      ((residual x (mix c.val true u.val v.val) : ℤ) : ℂ) = cell a w0 u v := by
    have he : mix c.val true u.val v.val = x ↔ u=a ∧ v=w0 := by
      constructor
      · intro e
        have hpair : (u,v)=(a,w0) := mix_injective_of_partial D c (by exact e.trans hx.symm)
        exact ⟨congrArg Prod.fst hpair,congrArg Prod.snd hpair⟩
      · rintro ⟨rfl,rfl⟩
        exact hx
    simp [residual,cell,he]
  have hflat : flat c T (perturbed T w0.val i0 z d) =
      (1 : Matrix (Code T) (Code T) ℂ)+(d:ℂ)•K+(d:ℂ)⁻¹•cell a w0 := by
    ext u v
    have hI := congrFun (congrFun (flat_indicator D c) u) v
    change indicator T (mix c.val true u.val v.val) = (1 : Matrix (Code T) (Code T) ℂ) u v at hI
    change indicator T _ + (d:ℂ)*K u v + (d:ℂ)⁻¹*(residual x (mix c.val true u.val v.val):ℂ) =
      (1 : Matrix (Code T) (Code T) ℂ) u v + (d:ℂ)*K u v + (d:ℂ)⁻¹*cell a w0 u v
    rw [hI,hR]
  rw [hflat]
  exact normalized_rank (by exact_mod_cast hd) a w0 hne K hK hentry

/-- Every balanced cut, including the opposite orientation. -/
theorem rank_all_cuts [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (H : IsFullOA T) (w0 : Code T) (i0 : Fin (2*k)) (z : α)
    (hz : z ≠ w0.val i0) (d : ℤ) (hd : d ≠ 0) (c : Cut k) :
    (flat c T (perturbed T w0.val i0 z d)).rank = Fintype.card (Code T)-1 := by
  classical
  by_cases hi0 : i0 ∈ c.val
  · exact rank_oriented H w0 i0 z hz d hd c hi0
  · let c' : Cut k := ⟨c.valᶜ,by rw [card_compl,Fintype.card_fin,c.property]; omega⟩
    have he : flat c T (perturbed T w0.val i0 z d) =
        (flat c' T (perturbed T w0.val i0 z d))ᵀ := by
      ext u v
      unfold flat
      change perturbed T w0.val i0 z d (mix c.val true u.val v.val) =
        perturbed T w0.val i0 z d (mix c.valᶜ true v.val u.val)
      congr 1
      funext i
      by_cases hi : i ∈ c.val <;> simp [mix,hi]
    rw [he,Matrix.rank_transpose]
    exact rank_oriented H w0 i0 z hz d hd c' (mem_compl.mpr hi0)

/-- A genuine matched arithmetic-grid tensor with one nonzero off-code
unit residual and exactly one rank drop in every balanced flattening.
This certifies a limitation of the flattening method, not a CP rank claim. -/
theorem exists_matched_flat_loss_one [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (H : IsFullOA T) (w0 : Code T) (i0 : Fin (2*k)) (z : α)
    (hz : z ≠ w0.val i0) (d : ℤ) (hd : d ≠ 0) (hk : 1 ≤ k) :
    ∃ (V : Tensor k α) (B R : Word k α→ℤ),
      OAEnergy.energy R=1 ∧ ¬ T (Function.update w0.val i0 z) ∧
      (∀ w, R w = residual (Function.update w0.val i0 z) w) ∧
      (∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w + (R w:ℂ) + ((d*d : ℤ):ℂ)*(B w:ℂ)) ∧
      ∀ c : Cut k, (flat c T V).rank = Fintype.card (Code T)-1 := by
  classical
  let x := Function.update w0.val i0 z
  refine ⟨perturbed T w0.val i0 z d,correction T i0 (w0.val i0) z,residual x, ?_,?_,fun _ => rfl,?_,?_⟩
  · have hf (w : Word k α) : (residual x w).natAbs^2 = if w=x then 1 else 0 := by
      by_cases he : w=x <;> simp [residual,he]
    simp [OAEnergy.energy,hf]
  · intro hx
    let J := (Finset.univ : Finset (Fin (2*k))).erase i0
    have hJ : k ≤ J.card := by simp [J]; omega
    obtain ⟨I,hIS,hI⟩ := exists_subset_card_eq hJ
    have he : x = w0.val := determines H hx w0.property I hI (by
      intro i hi
      have hn := (mem_erase.mp (hIS hi)).1
      simp [x,Function.update_of_ne hn])
    exact hz (by simpa [x] using congrFun he i0)
  · intro w
    unfold perturbed
    have hh : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast
    field_simp
    simp only [x]
    ring
  · exact rank_all_cuts H w0 i0 z hz d hd

/-- The actual balanced flattening, indexed by *all* half-words rather than
the code-indexed selected submatrix. -/
def fullFlat (c : Cut k) (V : Tensor k α) :
    Matrix (↥c.val → α) (↥(c.valᶜ) → α) ℂ :=
  fun a b => V (fun i => if hi : i ∈ c.val then a ⟨i,hi⟩ else b ⟨i,mem_compl.mpr hi⟩)

/-- For a full OA the code-selected flattening is just a bijective
reindexing of the actual unrestricted balanced flattening. -/
theorem fullFlat_rank [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (H : IsFullOA T) (V : Tensor k α) (c : Cut k) :
    (fullFlat c V).rank = (flat c T V).rank := by
  classical
  let c' : Cut k := ⟨c.valᶜ,by rw [card_compl,Fintype.card_fin,c.property]; omega⟩
  let e1 := Equiv.ofBijective _ (H c)
  let e2 := Equiv.ofBijective _ (H c')
  have he : (fullFlat c V).submatrix e1 e2 = flat c T V := by
    ext u v
    change V (fun i => if hi : i ∈ c.val then u.val i else v.val i) =
      V (mix c.val true u.val v.val)
    congr 1
  rw [←he,Matrix.rank_submatrix]

/-- Fully unconditional integer-grid and complete balanced-flattening
formulation of the one-cell matched obstruction. -/
theorem exists_matched_full_flat_loss_one [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (H : IsFullOA T) (w0 : Code T) (i0 : Fin (2*k)) (z : α)
    (hz : z ≠ w0.val i0) (d : ℤ) (hd : d ≠ 0) (hk : 1 ≤ k) :
    ∃ (V : Tensor k α) (Z B R : Word k α→ℤ),
      OAEnergy.energy R=1 ∧ ¬ T (Function.update w0.val i0 z) ∧
      (∀ w, R w = residual (Function.update w0.val i0 z) w) ∧
      (∀ w, (Z w:ℂ) = (d:ℂ)*V w) ∧
      (∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w + (R w:ℂ) + ((d*d : ℤ):ℂ)*(B w:ℂ)) ∧
      ∀ c : Cut k, (fullFlat c V).rank = Fintype.card (Code T)-1 := by
  classical
  obtain ⟨V,B,R,he,hoff,hr,hm,hrank⟩ := exists_matched_flat_loss_one H w0 i0 z hz d hd hk
  let Z : Word k α → ℤ := fun w => d*(if T w then 1 else 0)+R w+d*d*B w
  refine ⟨V,Z,B,R,he,hoff,hr,?_,hm,?_⟩
  · intro w
    rw [hm]
    by_cases hT : T w <;> simp [Z,indicator,hT]
  · intro c
    rw [fullFlat_rank H V c,hrank c]

end
end MatchedFullOALimitation

#print axioms MatchedFullOALimitation.rank_oriented
#print axioms MatchedFullOALimitation.rank_all_cuts
#print axioms MatchedFullOALimitation.exists_matched_flat_loss_one

#print axioms MatchedFullOALimitation.fullFlat_rank
#print axioms MatchedFullOALimitation.exists_matched_full_flat_loss_one
