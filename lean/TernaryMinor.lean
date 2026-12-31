import TernarySmallDet
import Mathlib.Data.ZMod.Basic

/- Actual 9x9 integer matrices. The determinant-rank interface at the source
   of the nonzero residual minor is isolated until a rank module is joined. -/
namespace TernaryCut
open Finset BigOperators Matrix
abbrev Mat9 := Matrix (Fin 9) (Fin 9) ℤ

def lift3 (M B : Mat9) : Mat9 :=
  Matrix.of fun i j => M i j + 3 * (if i=j then 1 else 0) + 9 * B i j

def fiveMinorsZero (A : Mat9) : Prop :=
  ∀ (r c : Fin 5 → Fin 9), (A.submatrix r c).det = 0

/-- The rank assumption on the corrected matrix forces every residual five
    minor determinant to vanish modulo three. -/
theorem residual_minor_dvd (M B : Mat9)
    (hy : fiveMinorsZero (lift3 M B)) (r c : Fin 5 → Fin 9) :
    (3:ℤ) ∣ (M.submatrix r c).det := by
  let f := Int.castRingHom (ZMod 3)
  have hcast : (M.submatrix r c).map f = ((lift3 M B).submatrix r c).map f := by
    ext i j
    have hz3 : (3:ZMod 3)=0 := by decide
    have hz9 : (9:ZMod 3)=0 := by decide
    by_cases hh : r i = c j <;> simp [lift3,f,hh,hz3,hz9]
  have hdet : f ((M.submatrix r c).det) = 0 := by
    calc
      f ((M.submatrix r c).det) = ((M.submatrix r c).map f).det := f.map_det _
      _ = (((lift3 M B).submatrix r c).map f).det := by rw [hcast]
      _ = f (((lift3 M B).submatrix r c).det) := (f.map_det _).symm
      _ = 0 := by rw [hy r c,map_zero]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hdet

/-- Once four rows have zero residual, choose those four rows and their matching
    four columns, plus one arbitrary row and a column from the complement.
    Division of those four rows by three is integral; their reduced diagonal
    block is I4. Thus the true five-minor vanishing forces the remaining entry
    to vanish mod 3. No Smith/kernel reduction is assumed. -/
theorem four_zero_rows_force_div
    (M B : Mat9) (hy : fiveMinorsZero (lift3 M B))
    (u : Fin 4 → Fin 9) (hu : Function.Injective u)
    (hzero : ∀ k l, M (u k) l = 0)
    (i j : Fin 9) (hj : ∀ k, u k ≠ j) :
    (3:ℤ) ∣ M i j := by
  let r : Fin 5 → Fin 9 := Fin.snoc u i
  let c : Fin 5 → Fin 9 := Fin.snoc u j
  let w : Fin 5 → ℤ := Fin.snoc (fun _ : Fin 4 => 3) 1
  let Z : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of
    (Fin.snoc (fun k : Fin 4 => fun l =>
      (if u k = c l then 1 else 0) + 3 * B (u k) (c l))
      (fun l => lift3 M B i (c l)))
  have hscale : Matrix.of (fun k l => w k * Z k l) = (lift3 M B).submatrix r c := by
    ext k l
    refine Fin.lastCases ?_ (fun a => ?_) k
    · simp only [w,Z,r,Matrix.of_apply,Matrix.submatrix_apply,Fin.snoc_last,one_mul]
    · simp only [w,Z,r,Matrix.of_apply,Matrix.submatrix_apply,Fin.snoc_castSucc,lift3,hzero,zero_add]
      split <;> ring
  have hprod : (∏ k : Fin 5, w k) = 81 := by
    rw [Fin.prod_univ_castSucc]
    simp only [w,Fin.snoc_last,Fin.snoc_castSucc]; norm_num [Fin.prod_univ_succ]
  have hZd : Z.det = 0 := by
    have hh := Matrix.det_mul_column w Z
    rw [hscale,hy r c,hprod] at hh
    omega
  let f := Int.castRingHom (ZMod 3)
  let V := Z.map f
  have hV : V.det = 0 := by
    change (f.mapMatrix Z).det = 0
    rw [← f.map_det,hZd,map_zero]
  have hz3 : (3:ZMod 3)=0 := by decide
  have hz9 : (9:ZMod 3)=0 := by decide
  have hdiag (a b : Fin 4) :
      V a.castSucc b.castSucc = (1 : Matrix (Fin 4) (Fin 4) (ZMod 3)) a b := by
    simp only [V,Z,Matrix.map_apply,Matrix.of_apply,Fin.snoc_castSucc,c]
    by_cases h : a=b
    · subst b
      simp [f,hz3]
    · have hne : u a ≠ u b := fun h' => h (hu h')
      simp [f,hne,h,hz3]
  have hoff (a : Fin 4) : V a.castSucc (Fin.last 4) = 0 := by
    simp only [V,Z,Matrix.map_apply,Matrix.of_apply,Fin.snoc_castSucc,c,Fin.snoc_last]
    simp [f,hj,hz3]
  have hlast : V (Fin.last 4) (Fin.last 4) = f (M i j) := by
    simp only [V,Z,Matrix.map_apply,Matrix.of_apply,Fin.snoc_last,c]
    by_cases h : i=j <;> simp [lift3,f,h,hz3,hz9]
  have hsub : V.submatrix (Fin.last 4).succAbove (Fin.last 4).succAbove =
      (1 : Matrix (Fin 4) (Fin 4) (ZMod 3)) := by
    ext a b
    rw [Matrix.submatrix_apply,Fin.succAbove_last_apply,Fin.succAbove_last_apply,hdiag]
  have hdet : V.det = f (M i j) := by
    rw [Matrix.det_succ_column V (Fin.last 4),Fin.sum_univ_castSucc]
    simp only [hoff,hlast,hsub,Matrix.det_one,zero_mul,mul_zero,sum_const_zero,zero_add,mul_one,Fin.val_last]; norm_num
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (hdet.symm.trans hV)

theorem nonzero_minor_needs_nonzero_col (A : Matrix (Fin 5) (Fin 5) ℤ)
    (hd : A.det ≠ 0) (j : Fin 5) : ∃ i, A i j ≠ 0 := by
  by_contra! hc
  exact hd (Matrix.det_eq_zero_of_column_eq_zero j hc)

/-- The joined minor formulation of the Q=3 integer-lift obstruction. Both
    hypotheses are actual determinants: all five-minors of the lift vanish;
    some injectively indexed residual five-minor is nonzero. The latter is
    the direct rank-subadditivity consequence in the mathematical theorem. -/
theorem ternary_minor_bound (M B : Mat9)
    (hy : fiveMinorsZero (lift3 M B))
    (hr : ∃ (r c : Fin 5 ↪ Fin 9), (M.submatrix r c).det ≠ 0) :
    10 ≤ energy M := by
  by_contra! hE
  obtain ⟨r,c,hd⟩ := hr
  let S : Finset (Fin 9) := univ.image r
  let D : Finset (Fin 9) := univ.image c
  have hs5 : S.card = 5 := by simp [S,card_image_of_injective _ r.injective]
  have hd5 : D.card = 5 := by simp [D,card_image_of_injective _ c.injective]
  have hminor := det_five_div_three_energy (M.submatrix r c) hd
    (residual_minor_dvd M B hy r c)
  have hsub := energy_subset M r c r.injective c.injective
  change energy (M.submatrix r c) = (∑ a ∈ S, ∑ b ∈ D, (M a b)^2) at hsub
  have hrect : 9 ≤ ∑ a ∈ S, ∑ b ∈ D, (M a b)^2 := by omega
  have hout : ∀ a b, a ∉ S ∨ b ∉ D → M a b = 0 := by
    intro a b h
    by_contra hn
    have hh := energy_off_rectangle M S D a b h hn
    omega
  have hcom : (Sᶜ : Finset (Fin 9)).card = 4 := by
    rw [card_compl,hs5]
    decide
  let e : Fin 4 ≃ ↥(Sᶜ : Finset (Fin 9)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hcom])
  let u : Fin 4 → Fin 9 := fun a => (e a).val
  have hu : Function.Injective u := fun a b h => e.injective (Subtype.ext h)
  have hun (a : Fin 4) : u a ∉ S := mem_compl.mp (e a).property
  have hz (a : Fin 4) (b : Fin 9) : M (u a) b = 0 :=
    hout _ _ (Or.inl (hun a))
  have hmeet : ∃ j, j ∈ S ∧ j ∈ D := by
    by_contra! hno
    have hdj : Disjoint S D := disjoint_left.mpr hno
    have hh := card_union_of_disjoint hdj
    have hle := card_le_univ (s := S ∪ D)
    simp [hs5,hd5] at hh hle
    omega
  obtain ⟨j,hjS,hjD⟩ := hmeet
  have hj (a : Fin 4) : u a ≠ j := by
    intro h
    exact hun a (h ▸ hjS)
  obtain ⟨b,_,hb⟩ := mem_image.mp (show j ∈ univ.image c from hjD)
  obtain ⟨a,ha⟩ := nonzero_minor_needs_nonzero_col (M.submatrix r c) hd b
  change M (r a) (c b) ≠ 0 at ha
  have han : M (r a) j ≠ 0 := by rwa [← hb]
  have hdiv := four_zero_rows_force_div M B hy u hu hz (r a) j hj
  obtain ⟨t,ht⟩ := hdiv
  have hts : t ≠ 0 := by intro h; simp [ht,h] at han
  have hsquare : 9 ≤ (M (r a) j)^2 := by
    rw [ht]
    rcases lt_or_gt_of_ne hts with htn | htp
    · nlinarith [mul_nonneg (show 0 ≤ -t-1 by omega) (show 0 ≤ -t+1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ t-1 by omega) (show 0 ≤ t+1 by omega)]
  have hb' : ∃ b' : Fin 5, b' ≠ b := by
    refine ⟨if b=0 then 1 else 0,?_⟩
    split <;> omega
  obtain ⟨b',hbb⟩ := hb'
  obtain ⟨a',ha'⟩ := nonzero_minor_needs_nonzero_col (M.submatrix r c) hd b'
  change M (r a') (c b') ≠ 0 at ha'
  have hjj : c b' ≠ j := by
    intro h
    exact hbb (c.injective (h.trans hb.symm))
  -- Sum over all 81 cells, using a product reindexing to separate the two
  -- distinct cells rather than any assumed rank bound on a single column.
  have heq : energy M = ∑ z : Fin 9 × Fin 9, (M z.1 z.2)^2 := by
    simp [energy,rowEnergy,Fintype.sum_prod_type]
  let p : Fin 9 × Fin 9 := (r a,j)
  let q : Fin 9 × Fin 9 := (r a',c b')
  let f : Fin 9 × Fin 9 → ℤ := fun z => (M z.1 z.2)^2
  have hpq : q ≠ p := by intro h; exact hjj (congrArg Prod.snd h)
  have hq : q ∈ (univ : Finset (Fin 9 × Fin 9)).erase p := mem_erase.mpr ⟨hpq,mem_univ _⟩
  have hle : f q ≤ ∑ z ∈ (univ : Finset (Fin 9 × Fin 9)).erase p, f z :=
    single_le_sum (f := f) (fun z _ => sq_nonneg (M z.1 z.2)) hq
  have hsum := sum_erase_add univ f (mem_univ p)
  have h1 : 1 ≤ f q := by
    change 1 ≤ (M (r a') (c b'))^2
    rcases lt_or_gt_of_ne ha' with hh | hh
    · nlinarith [mul_nonneg (show 0 ≤ -M (r a') (c b')-1 by omega)
        (show 0 ≤ -M (r a') (c b')+1 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ M (r a') (c b')-1 by omega)
        (show 0 ≤ M (r a') (c b')+1 by omega)]
  change 9 ≤ f p at hsquare
  change energy M = ∑ z, f z at heq
  omega

#print axioms residual_minor_dvd
#print axioms four_zero_rows_force_div
#print axioms ternary_minor_bound
end TernaryCut
