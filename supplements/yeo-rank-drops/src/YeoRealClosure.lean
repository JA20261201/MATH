import YeoAssembly
import ATG.Delete
import ATG.PathWitness

namespace RezeYeo
open ATG Matrix YeoMatrixBridge

/-- The original Yeo feasible error set (real Frobenius error, not the
integer energy of the cleared matrix). -/
def beyondErrors (n b q k : ℕ) : Set ℝ :=
  {e | ∃ Z : Matrix (Fin n) (Fin n) ℝ, ∃ K : Matrix (Fin n) (Fin n) ℤ,
      Grid ((2:ℤ)^b) Z ∧ Z.rank+k ≤ n ∧ error ((2:ℤ)^q) Z K=e}

theorem grid_real_lower_of_base (b q t k : ℕ) (hb : 0<b) (ht : b*t<b+q)
    {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (reg : RegularBase b q t) (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank+k≤n) :
    Real.sqrt ((k:ℝ)*(min t (2*(2^b)):ℕ)) / (2:ℝ)^b ≤ error ((2:ℤ)^q) Z K := by
  obtain ⟨A,ha,he⟩ := model_rank ((2:ℤ)^b) ((2:ℤ)^q) (by positivity) Z K hg
  have hm := matrix_lower_of_regular_base b q t k hb ht A K reg (by rw [ha]; exact hr)
  rw [← he, ← Support.cast_cost, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  have hreal : (k:ℝ)*(min t (2*(2^b)):ℕ) ≤ (Support.cost A:ℝ) := by exact_mod_cast hm
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hreal) (by positivity)

/-- The path construction attains the lower bound whenever the cutoff
is in the solved range and the paths fit the dimension. -/
theorem paths_exact_of_base {n b q k t : ℕ} (hb : 0<b) (ht : b*t<b+q)
    (hq : q≤b*t) (hcut : t≤2*(2^b)) (hfit : k*(t+1)≤n)
    (reg : RegularBase b q t) :
    IsLeast (beyondErrors n b q k) (Real.sqrt ((k:ℝ)*t)/(2:ℝ)^b) := by
  constructor
  · exact paths_upper b q hq hfit
  · rintro e ⟨Z,K,hg,hr,rfl⟩
    simpa only [min_eq_left hcut] using grid_real_lower_of_base b q t k hb ht Z K reg hg hr

/-- Necessity of the dimension bound below the ordinary deletion cap. -/
theorem paths_exact_iff_of_base {n b q k t : ℕ} (hb : 0<b) (ht : b*t<b+q)
    (hq : q≤b*t) (hcut : t≤2*(2^b)) (hsmall : t<(2^b:ℕ)^2)
    (reg : RegularBase b q t) :
    IsLeast (beyondErrors n b q k) (Real.sqrt ((k:ℝ)*t)/(2:ℝ)^b) ↔ k*(t+1)≤n := by
  constructor
  · intro he
    obtain ⟨Z,K,hg,hr,herr⟩ := he.1
    obtain ⟨A,ha,heA⟩ := model_rank ((2:ℤ)^b) ((2:ℤ)^q) (by positivity) Z K hg
    rw [← Support.cast_cost, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, herr] at heA
    have heq := (div_left_inj' (by positivity : (2:ℝ)^b≠0)).mp heA
    have heq2 := congrArg (fun s : ℝ => s^2) heq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at heq2
    have hc : Support.cost A=k*t := by exact_mod_cast heq2
    obtain ⟨_,hp⟩ := matrix_equality_of_regular_base b q t k hb ht hcut hsmall A K reg
      (by rw [ha]; exact hr) hc
    exact hp.dimension
  · intro hfit
    exact paths_exact_of_base hb ht hq hcut hfit reg

/-- With one fractional bit, every dimension attains the ordinary
diagonal-deletion cost once t≥4. -/
theorem one_bit_exact_of_base {n q k : ℕ} (hq : 4≤q) (hk : k≤n)
    (reg : RegularBase 1 q q) :
    IsLeast (beyondErrors n 1 q k) (Real.sqrt (k:ℝ)) := by
  constructor
  · exact delete_upper 1 q hk
  · rintro e ⟨Z,K,hg,hr,rfl⟩
    have h := grid_real_lower_of_base 1 q q k (by decide) (by omega) Z K reg hg hr
    have hm : min q (2*(2^1))=4 := by omega
    rw [hm] at h
    have heq : Real.sqrt ((k:ℝ)*(4:ℕ)) / (2:ℝ)^1 = Real.sqrt (k:ℝ) := by
      rw [Real.sqrt_mul (by positivity : 0≤(k:ℝ))]
      norm_num
    rwa [heq] at h

#print axioms grid_real_lower_of_base
#print axioms paths_exact_of_base
#print axioms paths_exact_iff_of_base
#print axioms one_bit_exact_of_base
end RezeYeo
