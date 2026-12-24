import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import ATG.Paths.Basic
import SchurGap

open scoped BigOperators
namespace RezeYeo

open ATG

/-- Every concrete Yeo signed-path family is a partial signed coordinate
permutation, so its matrix action is a contraction in squared Euclidean norm. -/
theorem signedPathEnergy {n k t : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : ATG.SignedPaths A k t) (x : Fin n → ℝ) :
    (∑ i, (∑ j, (A i j : ℝ)*x j)^2) ≤ ∑ j, (x j)^2 := by
  classical
  obtain ⟨e, hw, hs⟩ := h
  have hrow {i j l : Fin n} (hj : A i j ≠ 0) (hl : A i l ≠ 0) : j = l := by
    obtain ⟨r,p,hr,hp⟩ := hs i j hj
    obtain ⟨s,q,hs',hq⟩ := hs i l hl
    have he := e.injective (hr.trans hs'.symm)
    have hrs : r = s := congrArg Prod.fst he
    have hpq : p = q := Fin.ext (congrArg (fun z : Fin k × Fin (t+1) => z.2.val) he)
    subst s
    subst q
    exact hp.symm.trans hq
  have hcol {i j l : Fin n} (hj : A i l ≠ 0) (hl : A j l ≠ 0) : i = j := by
    obtain ⟨r,p,hr,hp⟩ := hs i l hj
    obtain ⟨s,q,hs',hq⟩ := hs j l hl
    have he := e.injective (hp.trans hq.symm)
    have hrs : r = s := congrArg Prod.fst he
    have he' := congrArg (fun z : Fin k × Fin (t+1) => z.2.val) he
    simp only [Fin.val_succ] at he'
    have hpq : p = q := Fin.ext (by omega)
    subst s
    subst q
    exact hr.symm.trans hs'
  have hunit {i j : Fin n} (hn : A i j ≠ 0) : (A i j : ℝ)^2 = 1 := by
    obtain ⟨r,p,hr,hp⟩ := hs i j hn
    rw [← hr, ← hp]
    exact_mod_cast hw r p
  let S : Finset (Fin n) := Finset.univ.filter (fun i => ∃ j, A i j ≠ 0)
  let f : Fin n → Fin n := fun i => if h : ∃ j, A i j ≠ 0 then Classical.choose h else i
  have hfind (i : Fin n) (hi : i ∈ S) : A i (f i) ≠ 0 := by
    have hex : ∃ j, A i j ≠ 0 := (Finset.mem_filter.mp hi).2
    simpa only [f, dite_eq_left hex] using Classical.choose_spec hex
  have hf : Set.InjOn f (↑S : Set (Fin n)) := by
    intro i hi j hj heq
    have hi' := hfind i hi
    have hj' := hfind j hj
    rw [heq] at hi'
    exact hcol hi' hj'
  have hterm (i : Fin n) : (∑ j, (A i j : ℝ)*x j)^2 =
      if i ∈ S then (x (f i))^2 else 0 := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      rw [Finset.sum_eq_single (f i)]
      · rw [mul_pow, hunit (hfind i hi), one_mul]
      · intro j _ hj
        have hz : A i j = 0 := by
          by_contra hn
          exact hj (hrow hn (hfind i hi))
        simp [hz]
      · simp
    · rw [ite_eq_right hi]
      have hz (j : Fin n) : A i j = 0 := by
        by_contra hn
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j,hn⟩⟩)
      simp [hz]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  -- S is already a subset of the full index set.
  have hfilter : (Finset.univ.filter fun i => i ∈ S) = S := by ext i; simp
  rw [hfilter]
  exact partialRoutingEnergy S f x hf

#print axioms signedPathEnergy

end RezeYeo

namespace RezeYeo

/-- Euclidean Cauchy-Schwarz in absolute-value form. -/
theorem absDotLe {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    |∑ i, f i*g i| ≤
      Real.sqrt (∑ i, (f i)^2) * Real.sqrt (∑ i, (g i)^2) := by
  classical
  apply abs_le.mpr
  constructor
  · have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -f i) g
    simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at h
    linarith
  · exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g

/-- Concrete row and column equations of a hypothetical kernel vector at
incident energy 2d, with the complement supplied as an actual Yeo signed
path matrix. Proves contradiction if the deleted coordinate is nonzero. -/
theorem signedPathKernelImpossible {n k t : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : ATG.SignedPaths A k t) (d a z : ℝ) (x u v : Fin n → ℝ)
    (hd : 4 ≤ d) (hz : z ≠ 0)
    (hfirst : (d+a)*z + ∑ i, u i*x i = 0)
    (hrest : ∀ i, d*x i + (∑ j, (A i j : ℝ)*x j) + v i*z = 0)
    (henergy : a^2 + (∑ i, (u i)^2) + (∑ i, (v i)^2) ≤ 2*d) : False := by
  classical
  let y : Fin n → ℝ := fun i => ∑ j, (A i j : ℝ)*x j
  let X := Real.sqrt (∑ i, (x i)^2)
  let U := Real.sqrt (∑ i, (u i)^2)
  let V := Real.sqrt (∑ i, (v i)^2)
  have hXn : 0 ≤ X := Real.sqrt_nonneg _
  have hUn : 0 ≤ U := Real.sqrt_nonneg _
  have hVn : 0 ≤ V := Real.sqrt_nonneg _
  have hXs : X^2=∑ i, (x i)^2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hUs : U^2=∑ i, (u i)^2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hVs : V^2=∑ i, (v i)^2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hy : (∑ i, (y i)^2) ≤ ∑ i, (x i)^2 := signedPathEnergy h x
  have hy' : Real.sqrt (∑ i, (y i)^2) ≤ X := Real.sqrt_le_sqrt hy
  have hxy : |∑ i, x i*y i| ≤ X*X := by
    exact (absDotLe x y).trans (mul_le_mul_of_nonneg_left hy' hXn)
  have hxv : |∑ i, x i*v i| ≤ X*V := absDotLe x v
  have hinner : d*(∑ i, (x i)^2) + (∑ i, x i*y i) + (∑ i, x i*v i)*z = 0 := by
    have hh : (∑ i, x i*(d*x i + y i + v i*z))=0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [y, hrest i]
    calc
      d*(∑ i, (x i)^2) + (∑ i, x i*y i) + (∑ i, x i*v i)*z
          = ∑ i, x i*(d*x i + y i + v i*z) := by
            rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = 0 := hh
  have hxylo := (abs_le.mp hxy).1
  have hxvbd : -(∑ i, x i*v i)*z ≤ (X*V)*|z| := by
    calc
      -(∑ i, x i*v i)*z ≤ |-(∑ i, x i*v i)*z| := le_abs_self _
      _ = |∑ i, x i*v i| *|z| := by rw [abs_mul, abs_neg]
      _ ≤ (X*V)*|z| := mul_le_mul_of_nonneg_right hxv (abs_nonneg _)
  have hbound₂ : (d-1)*X ≤ V*|z| := by
    by_cases hzero : X = 0
    · simp [hzero, mul_nonneg hVn (abs_nonneg _)]
    have hp : 0 < X := lt_of_le_of_ne hXn (Ne.symm hzero)
    have hmul : ((d-1)*X)*X ≤ (V*|z|)*X := by
      rw [← hXs] at hinner
      nlinarith [hinner, hxylo, hxvbd]
    exact le_of_mul_le_mul_right hmul hp
  have hbound₁ : |d+a| *|z| ≤ U*X := by
    have hh : (d+a)*z = -(∑ i, u i*x i) := by linarith
    rw [← abs_mul, hh, abs_neg]
    exact absDotLe u x
  apply kernelScalarImpossible d a |z| X U V hd (abs_pos.mpr hz) hUn hbound₁ hbound₂
  linarith [henergy,hUs,hVs]

#print axioms absDotLe
#print axioms signedPathKernelImpossible
end RezeYeo

namespace RezeYeo

/-- All coordinate-kernel possibilities, including a zero deleted
coordinate, are excluded for a signed-path complement and incident cost
at most 2d. This still assumes the row equations explicitly. -/
theorem signedPathNoKernel {n k t : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : ATG.SignedPaths A k t) (d a z : ℝ) (x u v : Fin n → ℝ)
    (hd : 4 ≤ d) (hnotzero : z ≠ 0 ∨ x ≠ 0)
    (hfirst : (d+a)*z + ∑ i, u i*x i = 0)
    (hrest : ∀ i, d*x i + (∑ j, (A i j : ℝ)*x j) + v i*z = 0)
    (henergy : a^2 + (∑ i, (u i)^2) + (∑ i, (v i)^2) ≤ 2*d) : False := by
  by_cases hz : z = 0
  · have hx : x ≠ 0 := hnotzero.resolve_left (by simp [hz])
    have hp : 0 < ∑ i, (x i)^2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by
        exact sq_pos_of_ne_zero hi⟩
    have hy (i : Fin n) : (∑ j, (A i j : ℝ)*x j) = -(d*x i) := by
      have hh := hrest i
      rw [hz, mul_zero, add_zero] at hh
      linarith
    have hb := signedPathEnergy h x
    simp_rw [hy, neg_sq, mul_pow, ← Finset.mul_sum] at hb
    have hD : 1 < d^2 := by nlinarith [sq_nonneg (d-4)]
    have hh : (∑ i, (x i)^2) < d^2*(∑ i, (x i)^2) := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hD hp
    exact (not_lt_of_ge hb) hh
  · exact signedPathKernelImpossible h d a z x u v hd hz hfirst hrest henergy

#print axioms signedPathNoKernel
end RezeYeo
