import GeneralEnergyLower
import OAEnergyThree

/-! A principal-minor obstruction which uses the original complex CP
decomposition and one shared pair of integral tensors. Loops carrying a
signed unit need not be charged to the vertex cover. -/
noncomputable section
open scoped BigOperators
open Finset Matrix OAGeneralCuts OAGeneralRigidity

namespace OASignedCover

/-- Pure matrix lemma: a signed diagonal residual preserves full rank when
the base and denominator share a divisor. The proof rescales rows; the
resulting matrix is the identity modulo the divisor (not necessarily prime). -/
theorem signed_diagonal_full {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m d Q : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0) (hmd : m ∣ d) (hmQ : m ∣ Q)
    (B : Matrix ι ι ℤ) (s : ι → ℤ) (A : Matrix ι ι ℂ)
    (hs : ∀ i, s i = 0 ∨ s i = 1 ∨ s i = -1)
    (ha : ∀ i j, (d : ℂ) * A i j =
      (d : ℂ) * ((1 : Matrix ι ι ℂ) i j + (Q : ℂ) * (B i j : ℂ)) +
      (if i = j then (s i : ℂ) else 0)) :
    Fintype.card ι ≤ A.rank := by
  classical
  obtain ⟨u, hu⟩ := hmd
  obtain ⟨v, hv⟩ := hmQ
  let L : Matrix ι ι ℤ := fun i j =>
    if s i = 0 then v * B i j else
    s i * u * ((1 : Matrix ι ι ℤ) i j + Q * B i j)
  let N : Matrix ι ι ℤ := 1 + m • L
  let a : ι → ℂ := fun i => if s i = 0 then 1 else (s i : ℂ)*(d : ℂ)
  have nd : N.det ≠ 0 := GeneralEnergyLower.one_lift_det_ne_zero L hm
  have nd' : (N.map (fun z : ℤ => (z : ℂ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast nd
  have nr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr nd'))
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have he : N.map (fun z : ℤ => (z : ℂ)) = Matrix.diagonal a * A := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [N, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    let z : ℤ := if i = j then 1 else 0
    have iz : ((1 : Matrix ι ι ℤ) i j) = z := rfl
    have cz : ((1 : Matrix ι ι ℂ) i j) = (z : ℂ) := by
      by_cases h : i = j <;> simp [z, Matrix.one_apply, h]
    have dd : (if i = j then (s i : ℂ) else 0) = (z : ℂ) * (s i : ℂ) := by
      by_cases h : i = j <;> simp [z, h]
    have h := ha i j
    rw [cz,dd] at h
    rcases hs i with hz | hp | hn
    · have t : A i j = (z : ℂ) + (Q : ℂ) * (B i j : ℂ) := by
        apply mul_left_cancel₀ hd'
        simpa [hz] using h
      simp only [L, a, hz, ite_true, iz, t, hv, Int.cast_add, Int.cast_mul, one_mul]
      ring
    · rw [hp, Int.cast_one, mul_one, hu, Int.cast_mul] at h
      simp only [L, a, hp, one_ne_zero, ite_false, iz, Int.cast_add, Int.cast_mul,
        Int.cast_one, one_mul, hu]
      linear_combination -h
    · rw [hn, Int.cast_neg, Int.cast_one, hu, Int.cast_mul] at h
      simp only [L, a, hn, neg_ne_zero.mpr one_ne_zero, ite_false, iz, Int.cast_add,
        Int.cast_mul, Int.cast_neg, Int.cast_one, hu]
      linear_combination h
  have hb := Matrix.rank_mul_le_right (Matrix.diagonal a) A
  rwa [← he, nr] at hb

/-- Any vertex cover H of the *off-diagonal* residual cells on a balanced
cut gives rank ≥ n − |H|. A signed diagonal term does not need deletion. -/
theorem rank_add_cover {k : ℕ} {α : Type*} [Fintype α]
    {T : Word k α → Prop} [Fintype (Code T)]
    (D : ProjectionInjective T) (c : Cut k) {d Q m : ℤ}
    (hm : 2 ≤ m) (hd : d ≠ 0) (hmd : m ∣ d) (hmQ : m ∣ Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (r : ℕ) (cp : CPAtMost V r) (H : Finset (Code T))
    (cover : ∀ i j : Code T, i ∉ H → j ∉ H → i ≠ j → intFlat c T R i j = 0)
    (hdiag : ∀ i : Code T, i ∉ H →
      intFlat c T R i i = 0 ∨ intFlat c T R i i = 1 ∨ intFlat c T R i i = -1) :
    Fintype.card (Code T) ≤ r + H.card := by
  classical
  let G := (Finset.univ : Finset (Code T)) \ H
  let J : G → Code T := fun i => i.val
  let A := (flat c T V).submatrix J J
  let K := (intFlat c T B).submatrix J J
  let s : G → ℤ := fun i => intFlat c T R (J i) (J i)
  have outside (i : G) : J i ∉ H := (Finset.mem_sdiff.mp i.property).2
  have hl := signed_diagonal_full hm hd hmd hmQ K s A (fun i => hdiag _ (outside i)) (by
    intro i j
    change (d : ℂ)*V (mix c.val true (J i).val (J j).val) = _
    rw [model]
    have hI := congrFun (congrFun (flat_indicator D c) (J i)) (J j)
    change indicator T _ = (1 : Matrix (Code T) (Code T) ℂ) (J i) (J j) at hI
    rw [hI]
    by_cases hij : i = j
    · subst j
      simp [s,K, intFlat]
      ring
    · have hv : J i ≠ J j := fun h => hij (Subtype.ext h)
      have hf := cover _ _ (outside i) (outside j) hv
      change R (mix c.val true (J i).val (J j).val) = 0 at hf
      simp [hf,K,intFlat,hij,hv]
      ring)
  have hr := Matrix.rank_submatrix_le (flat c T V) J J
  have hc := flat_rank_le cp T c
  have hG : G.card + H.card = Fintype.card (Code T) :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
  rw [Fintype.card_coe] at hl
  change G.card ≤ ((flat c T V).submatrix J J).rank at hl
  omega

#print axioms signed_diagonal_full
#print axioms rank_add_cover

/-- The vertex-cover bound is saturated only by a loopless matching.
No order, orientation, or small alphabet is assumed. -/
theorem tight_cover_matching {ι : Type*} [DecidableEq ι]
    (S : Finset (ι × ι)) {j : ℕ} (small : S.card ≤ j)
    (lb : ∀ H : Finset ι,
      (∀ x ∈ S, x.1 ≠ x.2 → x.1 ∈ H ∨ x.2 ∈ H) → j ≤ H.card) :
    S.card = j ∧
    (∀ x ∈ S, x.1 ≠ x.2) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∀ v, (v = x.1 ∨ v = x.2) → (v = y.1 ∨ v = y.2) → False) := by
  classical
  have img (U : Finset (ι × ι)) (x : ι × ι) (h : x ∈ U) :
      x.1 ∈ U.image Prod.fst := Finset.mem_image.mpr ⟨x,h,rfl⟩
  have tall := lb (S.image Prod.fst) (fun x hx _ => Or.inl (img S x hx))
  have sc : S.card = j := le_antisymm small (tall.trans Finset.card_image_le)
  refine ⟨sc, ?_, ?_⟩
  · intro x hx loop
    let U := S.erase x
    have h := lb (U.image Prod.fst) (by
      intro z hz nz
      apply Or.inl
      apply img U z
      exact Finset.mem_erase.mpr ⟨fun he => nz (he.symm ▸ loop), hz⟩)
    have a : (U.image Prod.fst).card ≤ U.card := Finset.card_image_le
    have b : U.card < S.card := Finset.card_erase_lt_of_mem hx
    omega
  · intro x hx y hy hxy v hvx hvy
    let U := (S.erase x).erase y
    let H := insert v (U.image Prod.fst)
    have vh : v ∈ H := Finset.mem_insert_self _ _
    have h := lb H (by
      intro z hz _
      by_cases e : z = x
      · subst z
        exact hvx.elim (fun e => Or.inl (e ▸ vh)) (fun e => Or.inr (e ▸ vh))
      by_cases f : z = y
      · subst z
        exact hvy.elim (fun e => Or.inl (e ▸ vh)) (fun e => Or.inr (e ▸ vh))
      apply Or.inl
      apply Finset.mem_insert_of_mem
      apply img U z
      exact Finset.mem_erase.mpr ⟨f,Finset.mem_erase.mpr ⟨e,hz⟩⟩)
    have a : H.card ≤ (U.image Prod.fst).card + 1 := Finset.card_insert_le _ _
    have b : (U.image Prod.fst).card ≤ U.card := Finset.card_image_le
    have c : U.card < (S.erase x).card :=
      Finset.card_erase_lt_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy,hy⟩)
    have d : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hx
    omega

/-- Under the actual ordinary CP bound and a three-unit shared tensor budget,
every cut of a nine-word array sees *three disjoint non-loop edges*.
No inverse matrix, chosen residual support, or cut-rank premise is supplied. -/
theorem ternary_saturated_cut {k : ℕ} {α : Type*} [Fintype α]
    {T : Word k α → Prop} [Fintype (Code T)] [DecidableEq (Code T)]
    (D : ProjectionInjective T) (c : Cut k) (hn : Fintype.card (Code T) = 9)
    {d Q m : ℤ} (hm : 2 ≤ m) (hd : d ≠ 0) (hmd : m ∣ d) (hmQ : m ∣ Q)
    (B R : Word k α → ℤ) (V : Tensor k α)
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w +
      (R w:ℂ) + ((d*Q:ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3) :
    let S := ModErrors.support (intFlat c T R)
    S.card = 3 ∧
    (∀ x ∈ S, x.1 ≠ x.2) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∀ v, (v = x.1 ∨ v = x.2) → (v = y.1 ∨ v = y.2) → False) := by
  classical
  let S := ModErrors.support (intFlat c T R)
  have small := (local_card_le_global D R c).trans (OAEnergyThree.small_support R (by omega))
  apply tight_cover_matching S small
  intro H hH
  have h := rank_add_cover D c hm hd hmd hmQ B R V model 6 cp H (by
    intro i l hi hl hil
    by_contra nz
    have mem : (i,l) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nz⟩
    exact (hH (i,l) mem hil).elim hi hl) (by
    intro i _
    by_cases z : intFlat c T R i i = 0
    · exact Or.inl z
    · exact Or.inr (OAEnergyThree.signed R (by omega) _ z))
  omega

#print axioms tight_cover_matching
#print axioms ternary_saturated_cut
end OASignedCover
