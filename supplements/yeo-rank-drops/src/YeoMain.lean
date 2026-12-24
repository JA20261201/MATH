import YeoFinal
import YeoRealClosure

/-! Final concrete statements. No unproved geometric premises are accepted here.
The original grid constraint, wrap spacing, raw rank, and decoded Frobenius
error are all the publisher's actual definitions. -/
namespace RezeYeo
open ATG Matrix YeoMatrixBridge

/-- For arbitrary positive b and q, the integer ceiling t=ceil(q/b)
satisfies both terminal-exponent bounds. -/
theorem ceiling_spec {b q : ℕ} (hb : 0<b) :
    q ≤ b*((q+b-1)/b) ∧ b*((q+b-1)/b)< b+q := by
  have hh := Nat.mod_add_div (q+b-1) b
  have hr := Nat.mod_lt (q+b-1) hb
  omega

/-- Exact lower bound in the original matrix error model, with no
nonsingularity restriction, for all dyadic precisions and all sizes. -/
theorem main_real_lower (b q k n : ℕ) (hb : 0<b)
    (Z : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hg : Grid ((2:ℤ)^b) Z) (hr : Z.rank+k≤n) :
    Real.sqrt ((k:ℝ)*(min ((q+b-1)/b) (2*(2^b)):ℕ)) / (2:ℝ)^b ≤ error ((2:ℤ)^q) Z K :=
  grid_real_lower_of_base b q ((q+b-1)/b) k hb (ceiling_spec (q:=q) hb).2
    Z K (regular_base b q ((q+b-1)/b) hb (ceiling_spec (q:=q) hb).2) hg hr

/-- Same theorem in the scaled, integral energy convention. -/
theorem main_integer_lower (b q k n : ℕ) (hb : 0<b)
    (A K : Matrix (Fin n) (Fin n) ℤ)
    (hr : (((2:ℤ)^b • (1:Mat n) + A + ((2:ℤ)^b*(2:ℤ)^q) • K).map
        (fun z=>(z:ℝ))).rank + k ≤ n) :
    k*min ((q+b-1)/b) (2*(2^b)) ≤ Support.cost A :=
  matrix_lower b q ((q+b-1)/b) k hb (ceiling_spec (q:=q) hb).2 A K hr

/-- Sharp attainment whenever the disjoint paths fit and t≤2d. -/
theorem main_paths_exact (n b q k : ℕ) (hb : 0<b)
    (hcut : (q+b-1)/b ≤ 2*(2^b))
    (hfit : k*(((q+b-1)/b)+1) ≤ n) :
    IsLeast (beyondErrors n b q k) (Real.sqrt ((k:ℝ)*((q+b-1)/b:ℕ))/(2:ℝ)^b) :=
  paths_exact_of_base hb (ceiling_spec (q:=q) hb).2 (ceiling_spec (q:=q) hb).1
    hcut hfit (regular_base b q ((q+b-1)/b) hb (ceiling_spec (q:=q) hb).2)

/-- Complete attainment-at-the-bound classification in the solved
range below the diagonal deletion cap, including the new t=2d boundary
when d≥4. The cost above the bound for smaller n is not determined. -/
theorem main_paths_exact_iff (n b q k : ℕ) (hb : 0<b)
    (hcut : (q+b-1)/b ≤ 2*(2^b)) (hsmall : (q+b-1)/b < (2^b:ℕ)^2) :
    IsLeast (beyondErrors n b q k) (Real.sqrt ((k:ℝ)*((q+b-1)/b:ℕ))/(2:ℝ)^b) ↔
      k*(((q+b-1)/b)+1)≤n :=
  paths_exact_iff_of_base hb (ceiling_spec (q:=q) hb).2 (ceiling_spec (q:=q) hb).1
    hcut hsmall (regular_base b q ((q+b-1)/b) hb (ceiling_spec (q:=q) hb).2)

/-- b=1 and q≥4: deletion is optimal in every dimension, and the minimal
absolute Frobenius error is sqrt(k). -/
theorem main_one_bit_exact (n q k : ℕ) (hq : 4≤q) (hk : k≤n) :
    IsLeast (beyondErrors n 1 q k) (Real.sqrt (k:ℝ)) :=
  one_bit_exact_of_base hq hk (regular_base 1 q q (by decide) (by omega))

#print axioms main_real_lower
#print axioms main_integer_lower
#print axioms main_paths_exact
#print axioms main_paths_exact_iff
#print axioms main_one_bit_exact

end RezeYeo
