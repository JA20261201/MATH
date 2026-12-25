import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Prime.Lemmas
/-! Matrix side of the cut spectrum: delete bad diagonal positions and the
rows touched by the residual. An arbitrary multiple of the modulus remains.
These are actual integer determinants and complex matrix ranks. -/
namespace OASpectrumMatrix
open Matrix Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- If every integral kernel vector is coordinatewise divisible by an integer m ≥ 2,
then there is no nonzero integral kernel vector, by infinite descent. -/
theorem det_of_divisible_kernel {m : ℤ} (hm2 : 2 ≤ m) (M : Matrix ι ι ℤ)
    (h : ∀ x : ι → ℤ, M *ᵥ x=0 → ∀ i, m ∣ x i) : M.det ≠ 0 := by
  intro hm
  obtain ⟨v,hv,hM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  apply hv
  funext i
  have aux : ∀ n : ℕ, ∀ x : ι → ℤ, (x i).natAbs=n → M *ᵥ x=0 → x i=0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hsize hker
      by_cases hzero : x i=0
      · exact hzero
      choose y hy using h x hker
      have hxy : x = (m:ℤ) • y := funext hy
      have hker' : M *ᵥ y=0 := by
        rw [hxy,Matrix.mulVec_smul] at hker
        funext j
        have he := congrFun hker j
        change (m:ℤ)*(M *ᵥ y) j = 0 at he
        exact (mul_eq_zero.mp he).resolve_left (by omega)
      have hi := hy i
      have habs : (x i).natAbs=m.natAbs*(y i).natAbs := by rw [hi,Int.natAbs_mul]
      have hpos : (x i).natAbs ≠ 0 := by simpa using hzero
      have hmn : 2 ≤ m.natAbs := by omega
      have hprod := Nat.mul_le_mul_right (y i).natAbs hmn
      have hlt : (y i).natAbs < n := by omega
      have yy := ih _ hlt y rfl hker'
      simpa [yy] using hi
  exact aux _ v rfl hM

/-- If no diagonal weight is zero modulo a common prime-power divisor of W,
then every lift diag(a) + W K has nonzero determinant. The case of the
empty index type is included. -/
theorem diagonal_lift_det_ne_zero {p W : ℤ} {e : ℕ} (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^e ∣ W) (a : ι → ℤ) (ha : ∀ i, ¬ p^e ∣ a i) (K : Matrix ι ι ℤ) :
    (diagonal a + W • K).det ≠ 0 := by
  apply det_of_divisible_kernel hp2
  intro x hker i
  by_contra hx
  apply ha i
  apply hp.pow_dvd_of_dvd_mul_right e hx
  have eq := congrFun hker i
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eq
  have he : a i*x i = -(W*(K *ᵥ x) i) := by omega
  rw [he]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hW _)

/-- For actual matrix entries: the rank dominates the count of good diagonal
indices left after bad and touched rows have been discarded. -/
theorem clean_principal_rank {p W : ℤ} {e : ℕ} (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^e ∣ W) (a : ι → ℤ) (K F : Matrix ι ι ℤ)
    (G : Finset ι) (ha : ∀ i ∈ G, ¬ p^e ∣ a i)
    (hF : ∀ i ∈ G, ∀ j ∈ G, F i j = 0) :
    G.card ≤ ((diagonal a + W • K + F).map (fun z : ℤ => (z : ℂ))).rank := by
  classical
  let S : Matrix G G ℤ := diagonal (fun i : G => a i.val) +
    W • K.submatrix Subtype.val Subtype.val
  have hdet : S.det ≠ 0 :=
    diagonal_lift_det_ne_zero (ι := G) hp hp2 hW _ (fun i : G => ha i.val i.property) _
  have hdc : (S.map (fun z : ℤ => (z : ℂ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdc)
  have hr := Matrix.rank_of_isUnit _ hu
  have eq : S.map (fun z : ℤ => (z : ℂ)) =
      ((diagonal a + W • K + F).map (fun z : ℤ => (z : ℂ))).submatrix
        (fun i : G => i.val) (fun i : G => i.val) := by
    ext i j
    simp only [S, Matrix.map_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hF _ i.property _ j.property, add_zero]
    by_cases hij : i = j
    · subst j
      simp
    · have hv : i.val ≠ j.val := fun he => hij (Subtype.ext he)
      simp [hij, hv, diagonal]
  have hm := Matrix.rank_submatrix_le ((diagonal a + W • K + F).map (fun z : ℤ => (z : ℂ)))
    (fun i : G => i.val) (fun i : G => i.val)
  rw [← eq,hr] at hm
  simpa using hm

/-- Charged defects are the bad diagonal sites and nonzero entries of F;
the row-deletion construction counts each row at most once even when that row has multiple errors; the support charge counts each nonzero entry. -/
theorem rank_loss_le_bad_add_support {p W : ℤ} {e : ℕ} (hp : Prime p) (hp2 : 2 ≤ p)
    (hW : p^e ∣ W) (a : ι → ℤ) (K F : Matrix ι ι ℤ) :
    Fintype.card ι ≤ ((diagonal a + W • K + F).map (fun z : ℤ => (z : ℂ))).rank +
      (Finset.univ.filter fun i => p^e ∣ a i).card +
      (Finset.univ.filter fun u : ι × ι => F u.1 u.2 ≠ 0).card := by
  classical
  let B := Finset.univ.filter fun i => p^e ∣ a i
  let U := Finset.univ.filter fun u : ι × ι => F u.1 u.2 ≠ 0
  let H := U.image Prod.fst
  let G := (Finset.univ : Finset ι) \ (B ∪ H)
  have clean (i : ι) (hi : i ∈ G) : i ∉ B ∧ i ∉ H := by simpa [G] using hi
  have ha (i : ι) (hi : i ∈ G) : ¬ p^e ∣ a i := by simpa [B] using (clean i hi).1
  have hf (i : ι) (hi : i ∈ G) (j : ι) (_hj : j ∈ G) : F i j = 0 := by
    by_contra hne
    apply (clean i hi).2
    exact Finset.mem_image.mpr ⟨(i,j),by simpa [U] using hne,rfl⟩
  have bound := clean_principal_rank hp hp2 hW a K F G ha hf
  have hU : H.card ≤ U.card := Finset.card_image_le
  have hBH := Finset.card_union_le B H
  have hsub := Finset.card_le_univ (B ∪ H)
  have hGc : G.card = Fintype.card ι - (B ∪ H).card := by
    simp [G, Finset.card_sdiff_of_subset]
  change Fintype.card ι ≤ _ + B.card + U.card
  omega

omit [DecidableEq ι] in
/-- Energy paid by the indices whose diagonal weights are multiples of P.
In particular this applies to any common prime-power divisor P of W. -/
theorem bad_diagonal_energy {P d : ℤ} (hd : 0 < d) (hP : 2*d ≤ P) (r : ι → ℤ) :
    (Finset.univ.filter (fun i => P ∣ d+r i)).card * d.natAbs^2 ≤
      ∑ i, (r i).natAbs^2 := by
  classical
  let B := Finset.univ.filter fun i => P ∣ d+r i
  have point (i : ι) (hi : i ∈ B) : d.natAbs^2 ≤ (r i).natAbs^2 := by
    have hv : P ∣ d+r i := (Finset.mem_filter.mp hi).2
    apply Nat.pow_le_pow_left
    by_contra! h
    have hpos : 0 < d+r i := by omega
    have hlt : d+r i < P := by omega
    have he := Int.eq_zero_of_dvd_of_nonneg_of_lt hpos.le hlt hv
    omega
  calc
    B.card * d.natAbs^2 = ∑ _i ∈ B, d.natAbs^2 := by simp
    _ ≤ ∑ i ∈ B, (r i).natAbs^2 := Finset.sum_le_sum point
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      (fun _ _ _ => Nat.zero_le _)

end OASpectrumMatrix
#print axioms OASpectrumMatrix.diagonal_lift_det_ne_zero
#print axioms OASpectrumMatrix.clean_principal_rank
#print axioms OASpectrumMatrix.rank_loss_le_bad_add_support
#print axioms OASpectrumMatrix.bad_diagonal_energy
