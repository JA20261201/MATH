import OA9ThirdLossReverseCut
import SignedCover

/-! From the original ordinary CP tensor and a single integral perturbation,
every nonzero flattened residual forces divisibility of the reverse correction.
This is the arithmetic input to the two-fibre contradiction, not that contradiction. -/
noncomputable section
open OAGeneralCuts OAGeneralRigidity Matrix OA9Third.ReverseCut
namespace OAActualReverse

private theorem enumerated {α : Type*} [Fintype α] [DecidableEq α] (F : Matrix α α ℤ)
    (e : Index ≃ α) (u : Edge ≃ ModErrors.support F) (i j : Index) :
    let I := fun k => e.symm (u k).val.1
    let J := fun k => e.symm (u k).val.2
    let s := fun k => F (u k).val.1 (u k).val.2
    (columnMatrix ℂ I s * rowMatrix ℂ J) i j = (F (e i) (e j) : ℂ) := by
  classical
  dsimp only
  rw [Matrix.mul_apply]
  let S := ModErrors.support F
  let φ (x : S) : ℂ := if x.val = (e i, e j) then (F (e i) (e j) : ℂ) else 0
  calc
    _ = ∑ k, φ (u k) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases a : (u k).val.1 = e i <;> by_cases b : (u k).val.2 = e j
      all_goals simp [φ, columnMatrix, rowMatrix, Pi.single_apply, Prod.ext_iff,
        Equiv.eq_symm_apply, a,b, eq_comm (a:=e i), eq_comm (a:=e j)]
    _ = ∑ x : S, φ x := u.sum_comp φ
    _ = _ := by
      by_cases h : (e i,e j) ∈ S
      · let x : S := ⟨(e i, e j), h⟩
        have hx (y : S) : y.val = (e i,e j) ↔ y = x := by
          change y.val = x.val ↔ y = x
          exact Subtype.ext_iff.symm
        simp [φ,hx]
      · have hx (y : S) : y.val ≠ (e i,e j) := fun hy => h (hy ▸ y.property)
        have hz : F (e i) (e j) = 0 := by
          by_contra hf
          exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
        simp [φ,hx,hz]

/-- For a full nine-label code-indexed cut with a three-unit budget, the
reverse coefficient is constrained by the **square of the whole grid**, not
just by a selected residue prime. The supports and rank bounds are derived. -/
theorem actual_reverse_cut
    {k : ℕ} {α : Type*} [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    [DecidableEq (Code T)] (D : ProjectionInjective T) (c : Cut k)
    (hn : Fintype.card (Code T) = 9) {d m : ℤ} (q : ℕ)
    (hq : 2 ≤ q) (hm : 2 ≤ m) (hd : d ≠ 0) (hmd : m ∣ d) (hmq : m ∣ (q : ℤ))
    (B R : Word k α → ℤ) (V : Tensor k α)
    (model : ∀ w, (d:ℂ)*V w = (d:ℂ)*indicator T w +
      (R w:ℂ) + ((d*(q:ℤ):ℤ):ℂ)*(B w:ℂ))
    (cp : CPAtMost V 6) (low : OAEnergy.energy R ≤ 3)
    (a b : Code T) (hr : intFlat c T R a b ≠ 0) :
    (q:ℤ)^2 ∣ d - intFlat c T R a b * q * intFlat c T B b a := by
  classical
  let F := intFlat c T R
  let S := ModErrors.support F
  obtain ⟨hs, hnl, _⟩ := OASignedCover.ternary_saturated_cut D c hn hm hd hmd hmq B R V model cp low
  let u : Edge ≃ S := (Finset.equivFinOfCardEq hs).symm
  let e : Index ≃ Code T := (Fintype.equivFinOfCardEq hn).symm
  let I := fun k => e.symm (u k).val.1
  let J := fun k => e.symm (u k).val.2
  let s := fun k => F (u k).val.1 (u k).val.2
  let B' := (intFlat c T B).submatrix e e
  let A := (flat c T V).submatrix e e
  have ground : ((d:ℂ) • ((Int.castRingHom ℂ).mapMatrix (grid (q:ℤ) B'))) +
      columnMatrix ℂ I s * rowMatrix ℂ J = (d:ℂ) • A := by
    ext i j
    rw [Matrix.add_apply, show (columnMatrix ℂ I s * rowMatrix ℂ J) i j =
      (F (e i) (e j) : ℂ) from enumerated F e u i j]
    have he := model (mix c.val true (e i).val (e j).val)
    have hI := congrFun (congrFun (flat_indicator D c) (e i)) (e j)
    change indicator T _ = (1 : Matrix (Code T) (Code T) ℂ) (e i) (e j) at hI
    rw [hI] at he
    change (d:ℂ) * (((1 : Sq ℤ) i j + (q:ℤ)*B' i j : ℤ):ℂ) +
      (F (e i) (e j):ℂ) = (d:ℂ) * V _
    have hdelta : (((1 : Sq ℤ) i j:ℤ):ℂ) = (1 : Matrix (Code T) (Code T) ℂ) (e i) (e j) := by
      by_cases hij : i=j <;> simp [Matrix.one_apply,hij]
    push_cast at he ⊢
    rw [hdelta]
    change (d:ℂ)*(_+(q:ℂ)*(B _:ℂ))+(R _:ℂ) = _
    linear_combination -he
  have h6 : (((d:ℂ) • ((Int.castRingHom ℂ).mapMatrix (grid (q:ℤ) B'))) +
      columnMatrix ℂ I s * rowMatrix ℂ J).rank ≤ 6 := by
    rw [ground, Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hd))]
    exact (Matrix.rank_submatrix_le _ _ _).trans (flat_rank_le cp T c)
  have hS : (a,b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
  let t := u.symm ⟨(a,b),hS⟩
  have hut : (u t).val = (a,b) := by simp [t]
  have hne : J t ≠ I t := by
    simpa [I,J,hut] using (hnl (a,b) hS).symm
  have h := reverse_cut_divisibility ℂ q hq d hd B' I J s h6 t hne
  simpa [F,B',I,J,s,hut] using h

/-- At matched precision the integer at the reverse splice is a *unit modulo
the entire grid*, hence nonzero at every prime factor. Input consists of the
original unscaled tensor, exact grid, shared lift, ordinary CP decomposition,
and norm budget; the integer residual is reconstructed, not presumed. -/
theorem matched_grid_reverse_coprime
    {k : ℕ} {α : Type*} [Fintype α] {T : Word k α → Prop} [Fintype (Code T)]
    [DecidableEq (Code T)] (D : ProjectionInjective T) (c : Cut k)
    (hn : Fintype.card (Code T) = 9) (q : ℕ) (hq : 2 ≤ q)
    (Z B : Word k α → ℤ) (V E : Tensor k α)
    (hZ : ∀ w, (Z w:ℂ) = (q:ℂ)*V w)
    (model : ∀ w, V w = indicator T w + (q:ℂ)*(B w:ℂ) + E w)
    (cp : CPAtMost V 6) (budget : (q:ℝ)^2 * (∑ w, Complex.normSq (E w)) < 4)
    (a b : Code T) (hr : E (mix c.val true a.val b.val) ≠ 0) :
    IsCoprime (intFlat c T B b a) (q:ℤ) := by
  classical
  let d : ℤ := q
  have hdz : d ≠ 0 := by dsimp [d]; omega
  have hd : 2 ≤ d := by dsimp [d]; exact_mod_cast hq
  let U : Word k α → ℤ := fun w => if T w then 1 else 0
  have hU (w : Word k α) : (U w:ℂ) = indicator T w := by
    by_cases h : T w <;> simp [U,indicator,h]
  let R : Word k α → ℤ := fun w => Z w - d * U w - d * d * B w
  have hR : ∀ w, (R w:ℂ) = (d:ℂ)*E w :=
    OAEnergy.residual_integral d d Z U B V E (by simpa [d] using hZ)
      (by intro w; rw [hU]; simpa [d] using model w)
  have hb := OAEnergyThree.energy_lt_four_of_budget R E d hR (by simpa [d] using budget)
  have hm (w : Word k α) : (d:ℂ)*V w = (d:ℂ)*indicator T w +
      (R w:ℂ) + ((d*(q:ℤ):ℤ):ℂ)*(B w:ℂ) := by
    rw [model,hR]
    simp only [d,Int.cast_mul,Int.cast_natCast]
    ring
  have hnon : intFlat c T R a b ≠ 0 := by
    intro h
    have hc := hR (mix c.val true a.val b.val)
    change R _ = 0 at h
    rw [h, Int.cast_zero] at hc
    exact hr ((mul_eq_zero.mp hc.symm).resolve_left (by exact_mod_cast hdz))
  obtain ⟨t,ht⟩ := actual_reverse_cut D c hn q hq hd hdz (dvd_refl d) (dvd_refl d) B R V
    hm cp (by omega) a b hnon
  let s := intFlat c T R a b
  let v := intFlat c T B b a
  change d - s * d * v = d ^ 2 * t at ht
  have he : d * (s * v + t * d) = d * 1 := by linear_combination -ht
  exact ⟨s,t,mul_left_cancel₀ hdz he⟩

#print axioms actual_reverse_cut
#print axioms matched_grid_reverse_coprime
end OAActualReverse
