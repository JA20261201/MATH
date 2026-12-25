import MatchedFullOALimitation

namespace MatchedManyOALimitation
open scoped BigOperators Matrix
open Matrix Finset OAGeneralCuts OAGeneralRigidity MatchedFullOALimitation
universe u
variable {α : Type u} {k : ℕ}
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- A matched square-zero forward and backward pair has exactly the rank
of its complementary projection. -/
theorem matrix_rank_reduction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℂ} (hd : d ≠ 0) (F K : Matrix ι ι ℂ) (hF : F*F=0) (hK : K*K=0) :
    ((1:Matrix ι ι ℂ)+d•K+d⁻¹•F).rank = ((1:Matrix ι ι ℂ)-F*K).rank := by
  let L : Matrix ι ι ℂ := 1+d⁻¹•F
  let R : Matrix ι ι ℂ := 1+d•K
  let P : Matrix ι ι ℂ := 1-F*K
  have hunitL : IsUnit L := by
    apply IsNilpotent.isUnit_one_add
    refine ⟨2,?_⟩
    rw [pow_two, smul_mul_smul,hF,smul_zero]
  have hunitR : IsUnit R := by
    apply IsNilpotent.isUnit_one_add
    refine ⟨2,?_⟩
    rw [pow_two, smul_mul_smul,hK,smul_zero]
  have hCross : F*K*(d•K)=0 := by
    rw [Matrix.mul_smul,mul_assoc,hK,mul_zero,smul_zero]
  have hPR : P*R=1+d•K-F*K := by
    dsimp [P,R]
    rw [sub_mul,one_mul,mul_add,mul_one,hCross,add_zero]
  have hfact : L*(P*R) = 1+d•K+d⁻¹•F := by
    rw [hPR]
    dsimp [L]
    simp only [add_mul,mul_sub,mul_add,mul_one,one_mul,smul_mul_assoc,Matrix.mul_smul,
      smul_smul,inv_mul_cancel₀ hd,one_smul,←mul_assoc,hF,zero_mul,smul_zero]
    abel
  have unitDetL := (Matrix.isUnit_iff_isUnit_det _).mp hunitL
  have unitDetR := (Matrix.isUnit_iff_isUnit_det _).mp hunitR
  rw [←hfact,Matrix.rank_mul_eq_right_of_det_ne_zero L _ (isUnit_iff_ne_zero.mp unitDetL),
    Matrix.rank_mul_eq_left_of_det_ne_zero R P (isUnit_iff_ne_zero.mp unitDetR)]

/-- Residual cells obtained by moving selected codewords in one coordinate. -/
def moved (T : Word k α → Prop) (S : Finset (Code T)) (i0 : Fin (2*k)) (z : α) :
    Finset (Word k α) := by
  classical
  exact S.image (fun w => Function.update w.val i0 z)

def manyResidual (T : Word k α → Prop) (S : Finset (Code T)) (i0 : Fin (2*k))
    (z : α) (w : Word k α) : ℤ := if w ∈ moved T S i0 z then 1 else 0

def manyPerturbed (T : Word k α → Prop) (S : Finset (Code T)) (i0 : Fin (2*k))
    (old z : α) (d : ℤ) : Tensor k α :=
  fun w => indicator T w + (d:ℂ)*(correction T i0 old z w:ℂ) +
    (d:ℂ)⁻¹*(manyResidual T S i0 z w:ℂ)

theorem moved_card {T : Word k α → Prop} (S : Finset (Code T)) (i0 : Fin (2*k))
    (old z : α) (hold : ∀ w∈S, w.val i0=old) :
    (moved T S i0 z).card = S.card := by
  classical
  unfold moved
  apply Finset.card_image_of_injOn
  intro u hu v hv he
  apply Subtype.ext
  funext i
  by_cases hi : i=i0
  · subst i
    exact (hold u hu).trans (hold v hv).symm
  · have hh := congrFun he i
    simpa [Function.update_of_ne hi] using hh

theorem manyResidual_energy [Fintype α] {T : Word k α → Prop}
    (S : Finset (Code T)) (i0 : Fin (2*k)) (old z : α) (hold : ∀ w∈S, w.val i0=old) :
    OAEnergy.energy (manyResidual T S i0 z) = S.card := by
  classical
  have hf (w : Word k α) : (manyResidual T S i0 z w).natAbs^2 = if w ∈ moved T S i0 z then 1 else 0 := by
    by_cases he : w ∈ moved T S i0 z <;> simp [manyResidual,he]
  simp only [OAEnergy.energy,hf]
  simp [moved_card S i0 old z hold]

theorem rank_oriented_many [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (H : IsFullOA T) (S : Finset (Code T)) (i0 : Fin (2*k)) (old z : α)
    (hold : ∀ w∈S, w.val i0=old) (hz : z ≠ old)
    (d : ℤ) (hd : d ≠ 0) (c : Cut k) (hi0 : i0 ∈ c.val) :
    (flat c T (manyPerturbed T S i0 old z d)).rank = Fintype.card (Code T)-S.card := by
  classical
  let D := determines H
  let e := Equiv.ofBijective _ (H c)
  let a : Code T → Code T := fun v => e.symm (fun i : c.val => if i.val=i0 then z else v.val i.val)
  have aspec (v : Code T) (i : Fin (2*k)) (hi : i ∈ c.val) :
      (a v).val i = if i=i0 then z else v.val i := by
    exact congrFun (e.apply_symm_apply (fun j : c.val => if j.val=i0 then z else v.val j.val)) ⟨i,hi⟩
  have ane (v : Code T) : (a v).val i0 = z := by simp [aspec v i0 hi0]
  have aInj (u v : Code T) (hu : u.val i0=old) (hv : v.val i0=old) (he : a u=a v) : u=v := by
    apply Subtype.ext
    apply D u.property v.property c.val c.property
    intro i hi
    by_cases hh : i=i0
    · subst i; exact hu.trans hv.symm
    · have heq := congrArg (fun w : Code T => w.val i) he
      rwa [aspec u i hi,aspec v i hi,ite_eq_right hh,ite_eq_right hh] at heq
  let U := S.image a
  have hU : U.card = S.card := Finset.card_image_of_injOn (fun u hu v hv he =>
    aInj u v (hold u hu) (hold v hv) he)
  let F : Matrix (Code T) (Code T) ℂ := fun u v => (manyResidual T S i0 z (mix c.val true u.val v.val):ℂ)
  let K : Matrix (Code T) (Code T) ℂ := fun u v => (correction T i0 old z (mix c.val true u.val v.val):ℂ)
  have hIc : (c.valᶜ).card = k := by rw [card_compl,Fintype.card_fin,c.property]; omega
  have hKval (u v : Code T) : K u v = if u.val i0=old ∧ v=a u then 1 else 0 := by
    have he : ((mix c.val true u.val v.val) i0=old ∧
        T (Function.update (mix c.val true u.val v.val) i0 z)) ↔
        u.val i0=old ∧ v=a u := by
      constructor
      · rintro ⟨h1,h2⟩
        have hv : Function.update (mix c.val true u.val v.val) i0 z = v.val := by
          apply D h2 v.property c.valᶜ hIc
          intro i hi
          have hn : i ≠ i0 := fun hh => (mem_compl.mp hi) (hh.symm ▸ hi0)
          simp [mix,mem_compl.mp hi,Function.update_of_ne hn]
        refine ⟨by simpa [mix,hi0] using h1,?_⟩
        apply Subtype.ext
        apply D v.property (a u).property c.val c.property
        intro i hi
        rw [aspec u i hi,←hv]
        by_cases h : i=i0
        · subst i; simp
        · simp [mix,hi,h]
      · rintro ⟨h1,rfl⟩
        refine ⟨by simpa [mix,hi0] using h1,?_⟩
        have he : Function.update (mix c.val true u.val (a u).val) i0 z = (a u).val := by
          funext i
          by_cases h : i=i0
          · subst i; simp [ane]
          · by_cases hi : i ∈ c.val
            · simp [mix,hi,aspec u i hi,h]
            · simp [Function.update_of_ne h,mix,hi]
        exact he.symm ▸ (a u).property
    simp [K,correction,he]
  have hFval (u v : Code T) : F u v = if v∈S ∧ u=a v then 1 else 0 := by
    have he : mix c.val true u.val v.val ∈ moved T S i0 z ↔ v∈S ∧ u=a v := by
      constructor
      · intro h
        obtain ⟨w,hw,hw'⟩ := mem_image.mp h
        have hv : v=w := by
          apply Subtype.ext
          apply D v.property w.property c.valᶜ hIc
          intro i hi
          have hn : i ≠ i0 := fun hh => (mem_compl.mp hi) (hh.symm ▸ hi0)
          have h := congrFun hw' i
          simpa [mix,mem_compl.mp hi,Function.update_of_ne hn] using h.symm
        subst w
        refine ⟨hw,?_⟩
        apply Subtype.ext
        apply D u.property (a v).property c.val c.property
        intro i hi
        rw [aspec v i hi]
        have h := congrFun hw' i
        by_cases hh : i=i0
        · subst i; simpa [mix,hi0] using h.symm
        · simpa [mix,hi,hh,Function.update_of_ne hh] using h.symm
      · rintro ⟨hv,rfl⟩
        apply mem_image.mpr
        refine ⟨v,hv,?_⟩
        funext i
        by_cases hi : i ∈ c.val
        · rw [show mix c.val true (a v).val v.val i=(a v).val i by simp [mix,hi],aspec v i hi]
          by_cases hh : i=i0
          · subst i; simp
          · simp [hh]
        · have hn : i ≠ i0 := fun hh => hi (hh.symm ▸ hi0)
          simp [mix,hi,Function.update_of_ne hn]
    simp [F,manyResidual,he]
  have hFF : F*F=0 := by
    ext u v
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [hFval,hFval]
    split_ifs with h1 h2
    · exact False.elim (hz ((ane v).symm.trans ((congrArg (fun w : Code T => w.val i0) h2.2).symm.trans (hold j h1.1))))
    all_goals simp
  have hKK : K*K=0 := by
    ext u v
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [hKval,hKval]
    split_ifs with h1 h2
    · exact False.elim (hz ((ane u).symm.trans ((congrArg (fun w : Code T => w.val i0) h1.2).symm.trans h2.1)))
    all_goals simp
  have hFK : F*K=Matrix.diagonal (fun u : Code T => if u∈U then (1:ℂ) else 0) := by
    ext u v
    rw [Matrix.mul_apply]
    by_cases h : u=v
    · subst v
      rw [Matrix.diagonal_apply_eq]
      by_cases hu : u∈U
      · obtain ⟨w,hw,hw'⟩ := Finset.mem_image.mp hu
        rw [ite_eq_left hu,Finset.sum_eq_single w]
        · simp [hFval,hKval,hw,hold w hw,hw'.symm]
        · intro j _ hj
          rw [hFval]
          by_cases hh : j∈S ∧ u=a j
          · exfalso
            exact hj (aInj j w (hold j hh.1) (hold w hw) (hh.2.symm.trans hw'.symm))
          · simp [hh]
        · simp
      · rw [ite_eq_right hu]
        apply Finset.sum_eq_zero
        intro j _
        rw [hFval]
        have hh : ¬ (j∈S ∧ u=a j) := by
          rintro ⟨hS,he⟩
          exact hu (Finset.mem_image.mpr ⟨j,hS,he.symm⟩)
        simp [hh]
    · rw [Matrix.diagonal_apply_ne _ h]
      apply Finset.sum_eq_zero
      intro j _
      rw [hFval,hKval]
      split_ifs with h1 h2
      · exact False.elim (h (h1.2.trans h2.2.symm))
      all_goals simp
  have hflat : flat c T (manyPerturbed T S i0 old z d) =
      (1:Matrix (Code T) (Code T) ℂ)+(d:ℂ)•K+(d:ℂ)⁻¹•F := by
    ext u v
    have hI := congrFun (congrFun (flat_indicator D c) u) v
    change indicator T (mix c.val true u.val v.val) = (1 : Matrix (Code T) (Code T) ℂ) u v at hI
    change indicator T _ + (d:ℂ)*K u v + (d:ℂ)⁻¹*F u v =
      (1 : Matrix (Code T) (Code T) ℂ) u v + (d:ℂ)*K u v + (d:ℂ)⁻¹*F u v
    rw [hI]
  rw [hflat,matrix_rank_reduction (by exact_mod_cast hd) F K hFF hKK,hFK]
  have he : (1 : Matrix (Code T) (Code T) ℂ) - Matrix.diagonal (fun u : Code T => if u∈U then (1:ℂ) else 0) =
      Matrix.diagonal (fun u : Code T => if u∈U then (0:ℂ) else 1) := by
    ext u v
    by_cases h : u=v
    · subst v
      by_cases hh : u∈U <;> simp [hh]
    · simp [Matrix.one_apply_ne h,Matrix.diagonal_apply_ne _ h]
  rw [he,Matrix.rank_diagonal]
  have hcard : ((Finset.univ : Finset (Code T)).filter (fun u => (if u∈U then (0:ℂ) else 1) ≠ 0)) =
      (univ \ U) := by
    ext u
    by_cases hu : u∈U <;> simp [hu]
  rw [Fintype.card_subtype,hcard,Finset.card_sdiff_of_subset (subset_univ U),card_univ,hU]

/-- Every cut orientation has the same prescribed rank loss. -/
theorem rank_all_cuts_many [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (H : IsFullOA T) (S : Finset (Code T)) (i0 : Fin (2*k)) (old z : α)
    (hold : ∀ w∈S, w.val i0=old) (hz : z ≠ old)
    (d : ℤ) (hd : d ≠ 0) (c : Cut k) :
    (flat c T (manyPerturbed T S i0 old z d)).rank = Fintype.card (Code T)-S.card := by
  classical
  by_cases hi0 : i0 ∈ c.val
  · exact rank_oriented_many H S i0 old z hold hz d hd c hi0
  · let c' : Cut k := ⟨c.valᶜ,by rw [card_compl,Fintype.card_fin,c.property]; omega⟩
    have he : flat c T (manyPerturbed T S i0 old z d) =
        (flat c' T (manyPerturbed T S i0 old z d))ᵀ := by
      ext u v
      change manyPerturbed T S i0 old z d (mix c.val true u.val v.val) =
        manyPerturbed T S i0 old z d (mix c.valᶜ true v.val u.val)
      congr 1
      funext i
      by_cases hi : i ∈ c.val <;> simp [mix,hi]
    rw [he,Matrix.rank_transpose]
    exact rank_oriented_many H S i0 old z hold hz d hd c' (mem_compl.mpr hi0)

/-- All moved residual cells are genuinely outside the code. -/
theorem moved_off_code {T : Word k α → Prop} (D : ProjectionInjective T)
    (S : Finset (Code T)) (i0 : Fin (2*k)) (old z : α)
    (hold : ∀ w∈S, w.val i0=old) (hz : z ≠ old) (hk : 1 ≤ k)
    {x : Word k α} (hx : x ∈ moved T S i0 z) : ¬T x := by
  classical
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  intro hT
  let J := (Finset.univ : Finset (Fin (2*k))).erase i0
  have hJ : k ≤ J.card := by simp [J]; omega
  obtain ⟨I,hIS,hI⟩ := exists_subset_card_eq hJ
  have he : Function.update w.val i0 z = w.val := D hT w.property I hI (by
    intro i hi
    have hn := (mem_erase.mp (hIS hi)).1
    simp [Function.update_of_ne hn])
  exact hz ((by simpa using congrFun he i0 : z = w.val i0).trans (hold w hw))

/-- An arbitrary subset of one symbol layer can be moved, dropping exactly
its size from every unrestricted balanced matrix rank at unit energy cost.
No CP or border CP rank upper bound is asserted. -/
theorem exists_matched_full_flat_loss_many [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (H : IsFullOA T) (S : Finset (Code T)) (i0 : Fin (2*k)) (old z : α)
    (hold : ∀ w∈S, w.val i0=old) (hz : z ≠ old)
    (d : ℤ) (hd : d ≠ 0) (hk : 1 ≤ k) :
    ∃ (V : Tensor k α) (Z B R : Word k α→ℤ),
      OAEnergy.energy R=S.card ∧
      (∀ w, R w = manyResidual T S i0 z w) ∧
      (∀ w, R w ≠ 0 → ¬T w) ∧
      (∀ w, (Z w:ℂ) = (d:ℂ)*V w) ∧
      (∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w+(R w:ℂ)+((d*d : ℤ):ℂ)*(B w:ℂ)) ∧
      ∀ c : Cut k, (fullFlat c V).rank = Fintype.card (Code T)-S.card := by
  classical
  let B := correction T i0 old z
  let R := manyResidual T S i0 z
  let V := manyPerturbed T S i0 old z d
  let Z : Word k α → ℤ := fun w => d*(if T w then 1 else 0)+R w+d*d*B w
  have hm (w : Word k α) :
      (d:ℂ)*V w = (d:ℂ)*indicator T w+(R w:ℂ)+((d*d : ℤ):ℂ)*(B w:ℂ) := by
    dsimp [V,manyPerturbed,B,R]
    have hh : (d:ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast
    field_simp
    ring
  refine ⟨V,Z,B,R,manyResidual_energy S i0 old z hold,fun _ => rfl,?_,?_,hm,?_⟩
  · intro w hw
    have hh : w ∈ moved T S i0 z := by
      by_contra h
      exact hw (by simp [R,manyResidual,h])
    exact moved_off_code (determines H) S i0 old z hold hz hk hh
  · intro w
    rw [hm]
    by_cases hT : T w <;> simp [Z,indicator,hT]
  · intro c
    rw [fullFlat_rank H V c]
    exact rank_all_cuts_many H S i0 old z hold hz d hd c

/-- All integer losses up to the cardinality of one symbol layer are
attained simultaneously by the full balanced flattenings. -/
theorem exists_matched_full_flat_loss_j [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    (H : IsFullOA T) (i0 : Fin (2*k)) (old z : α) (hz : z ≠ old)
    (d : ℤ) (hd : d ≠ 0) (hk : 1 ≤ k) (j : ℕ)
    (hj : j ≤ ((univ : Finset (Code T)).filter fun w => w.val i0=old).card) :
    ∃ (V : Tensor k α) (Z B R : Word k α→ℤ),
      OAEnergy.energy R=j ∧ (∀ w, R w ≠ 0 → ¬T w) ∧
      (∀ w, (Z w:ℂ) = (d:ℂ)*V w) ∧
      (∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w+(R w:ℂ)+((d*d : ℤ):ℂ)*(B w:ℂ)) ∧
      ∀ c : Cut k, (fullFlat c V).rank = Fintype.card (Code T)-j := by
  classical
  obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq hj
  obtain ⟨V,Z,B,R,he,_hr,hoff,hgrid,hm,hrank⟩ := exists_matched_full_flat_loss_many
    H S i0 old z (fun w hw => (mem_filter.mp (hS hw)).2) hz d hd hk
  exact ⟨V,Z,B,R,he.trans hcard,hoff,hgrid,hm,fun c => by rw [hrank c,hcard]⟩

end
end MatchedManyOALimitation
#print axioms MatchedManyOALimitation.matrix_rank_reduction
#print axioms MatchedManyOALimitation.moved_card
#print axioms MatchedManyOALimitation.manyResidual_energy
#print axioms MatchedManyOALimitation.rank_oriented_many

#print axioms MatchedManyOALimitation.rank_all_cuts_many
#print axioms MatchedManyOALimitation.moved_off_code
#print axioms MatchedManyOALimitation.exists_matched_full_flat_loss_many
#print axioms MatchedManyOALimitation.exists_matched_full_flat_loss_j
