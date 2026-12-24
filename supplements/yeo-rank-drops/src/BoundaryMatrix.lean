import PathEnergy
import ATG.Support.Basic
import PrincipalDeletion

open scoped BigOperators
namespace RezeYeo
open ATG Matrix

/-- Boundary equality exclusion in the concrete integer matrix model:
a deleted principal matrix of signed paths, with incident cost ≤ 2d,
forces the full corrected matrix to be nonsingular for d≥4. -/
theorem boundaryDetNonzero {n k t : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (p : Fin (n+1)) (d : ℤ)
    (hd : 4 ≤ d)
    (hpaths : ATG.SignedPaths (ATG.PrincipalDeletion.principal A p) k t)
    (hbudget : (ATG.PrincipalDeletion.incident A p : ℤ) ≤ 2*d) :
    (d • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) + A).det ≠ 0 := by
  classical
  intro hdet
  let C := d • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) + A
  have hdetR : (C.map (fun z => (z : ℝ))).det = 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hdet
  obtain ⟨w, hw, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetR
  let z : ℝ := w p
  let x : Fin n → ℝ := fun i => w (p.succAbove i)
  let u : Fin n → ℝ := fun i => A p (p.succAbove i)
  let v : Fin n → ℝ := fun i => A (p.succAbove i) p
  let a : ℝ := A p p
  have hnonzero : z ≠ 0 ∨ x ≠ 0 := by
    by_contra! hn
    apply hw
    funext i
    by_cases hi : i = p
    · subst i
      exact hn.1
    · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq_iff.mpr hi
      exact congrFun hn.2 j
  have hker' (i : Fin (n+1)) :
      (∑ j, (C i j : ℝ)*w j)=0 := by
    have hh := congrFun hker i
    simpa [Matrix.mulVec,dotProduct] using hh
  have hC (i j : Fin (n+1)) : (C i j : ℝ) =
      (if i=j then (d:ℝ) else 0) + (A i j : ℝ) := by
    by_cases hij : i=j
    · simp only [C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        ite_eq_left hij, mul_one, Int.cast_add]
    · simp only [C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        ite_eq_right hij, mul_zero, zero_add]
  have hfirst : ((d:ℝ)+a)*z + ∑ i, u i*x i = 0 := by
    have hh := hker' p
    rw [Fin.sum_univ_succAbove _ p] at hh
    simpa only [hC, ite_true, ite_eq_right (Fin.ne_succAbove p _),
      zero_add, a,z,u,x] using hh
  have hrest (i : Fin n) :
      (d:ℝ)*x i + (∑ j, ((ATG.PrincipalDeletion.principal A p i j : ℤ):ℝ)*x j) + v i*z = 0 := by
    have hh := hker' (p.succAbove i)
    rw [Fin.sum_univ_succAbove _ p] at hh
    have hcross : (C (p.succAbove i) p : ℝ) * w p = v i*z := by
      simp only [hC, ite_eq_right (Fin.succAbove_ne p i), zero_add,v,z]
    rw [hcross] at hh
    have hsum :
        (∑ j : Fin n, (C (p.succAbove i) (p.succAbove j) : ℝ) * w (p.succAbove j)) =
          (d:ℝ)*x i + ∑ j, ((ATG.PrincipalDeletion.principal A p i j : ℤ):ℝ)*x j := by
      simp only [hC, Fin.succAbove_right_inj, add_mul, Finset.sum_add_distrib, x,
        ATG.PrincipalDeletion.principal, Matrix.submatrix_apply]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · simp
    rw [hsum] at hh
    linarith
  have henergy : a^2 + (∑ j, (u j)^2) + (∑ j, (v j)^2) ≤ 2*(d:ℝ) := by
    have hs : (ATG.PrincipalDeletion.incident A p : ℝ) =
        a^2 + (∑ j, (u j)^2) + (∑ j, (v j)^2) := by
      have hsi : (ATG.PrincipalDeletion.incident A p : ℤ) =
          (A p p)^2 + (∑ j : Fin n, (A p (p.succAbove j))^2) +
            (∑ j : Fin n, (A (p.succAbove j) p)^2) := by
        unfold ATG.PrincipalDeletion.incident
        rw [Fin.sum_univ_succAbove _ p]
        simp [sq_abs]
      dsimp [a,u,v]
      exact_mod_cast hsi
    rw [← hs]
    exact_mod_cast hbudget
  exact signedPathNoKernel hpaths d a z x u v (by exact_mod_cast hd) hnonzero hfirst hrest henergy

#print axioms boundaryDetNonzero
end RezeYeo
