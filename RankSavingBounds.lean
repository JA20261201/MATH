import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# Rank saving, lower bounds (Lean and Mathlib v4.37.1)

Main results: `rationalLower` and `heightLower`. We write T y z i with
the first input i stored last. The condition `cap` controls how many rows
can be completed to a nonsingular square matrix. `borderCap` deduces it
from complex border rank. Charts of a kernel replace singular-value
estimates by determinant inequalities. All constants precede the
approximations in the final quantified statements.
-/

/-! ## Integer volume bounds in an adapted coordinate system -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Vec (ι : Type) := ι → ℝ
abbrev Sq (ι : Type) := Matrix ι ι ℝ
def vanishes (F : Set (Vec ι)) (x : Vec ι) := ∀ f ∈ F, f ⬝ᵥ x = 0
def integral (x : Vec ι) := ∀ i, ∃ z : ℤ, x i = z
def uses (F : Set (Vec ι)) (s : Finset ι) (M : Sq ι) := ∀ i ∈ s, M i ∈ F
def cap (F : Set (Vec ι)) (m : ℕ) := ∀ (s : Finset ι) (M : Sq ι),
  uses F s M → M.det ≠ 0 → s.card ≤ m
def eps (j : ι) : Vec ι := Pi.single j 1

lemma eps_dot (j : ι) (x : Vec ι) : eps j ⬝ᵥ x = x j := by simp [eps]

lemma detInt (M : Sq ι) (h : ∀ i, integral (M i)) : ∃ z : ℤ, M.det = z := by
  unfold integral at h
  choose z hz using h
  let Z : Matrix ι ι ℤ := Matrix.of z
  have e : M = (Int.castRingHom ℝ).mapMatrix Z := by ext i j; exact hz i j
  exact ⟨Z.det,by rw [e,← RingHom.map_det]; rfl⟩

lemma detGap (M : Sq ι) (h : ∀ i, integral (M i)) (ne : M.det ≠ 0) :
    1 ≤ |M.det| := by
  obtain ⟨z,hz⟩ := detInt M h
  rw [hz] at ne ⊢
  exact_mod_cast Int.one_le_abs (show z ≠ 0 by exact_mod_cast ne)

def dualRow (M : Sq ι) (i : ι) : Vec ι := Mᵀ.adjugate i

lemma updateDet (M : Sq ι) (i : ι) (x : Vec ι) :
    (M.updateRow i x).det = x ⬝ᵥ dualRow M i := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, dotProduct_comm]
  rfl

lemma diagDual (M : Sq ι) (i : ι) : M i ⬝ᵥ dualRow M i = M.det := by
  rw [← updateDet, updateRow_eq_self]

lemma offDual (M : Sq ι) {i j : ι} (ne : j ≠ i) : M j ⬝ᵥ dualRow M i = 0 := by
  rw [← updateDet, det_updateRow_eq_zero ne]

structure Chart (F : Set (Vec ι)) (J : Finset ι) (u : ι → Vec ι) : Prop where
  ker : ∀ j ∈ J, vanishes F (u j)
  small : ∀ j ∈ J, ∀ i, |u j i| ≤ 1
  unit : ∀ j ∈ J, ∀ i ∈ J, u j i = if i = j then 1 else 0

lemma chartRestrict {F : Set (Vec ι)} {J : Finset ι} {u : ι → Vec ι}
    (h : Chart F J u) {K : Finset ι} (sub : K ⊆ J) : Chart F K u :=
  ⟨fun i hi => h.ker i (sub hi),fun i hi => h.small i (sub hi),
   fun j hj i hi => h.unit j (sub hj) i (sub hi)⟩

def basisRows (ι : Type) [DecidableEq ι] := Set.range (@eps ι _)

theorem maxRows (F : Set (Vec ι)) (fin : F.Finite) :
    ∃ (s : Finset ι) (M : Sq ι), M.det ≠ 0 ∧ uses F s M ∧
    uses (basisRows ι) sᶜ M ∧
    (∀ t N, uses F t N → uses (basisRows ι) tᶜ N → N.det ≠ 0 → t.card ≤ s.card) ∧
    (∀ N, uses F s N → uses (basisRows ι) sᶜ N → |N.det| ≤ |M.det|) := by
  classical
  let ok (s : Finset ι) (M : Sq ι) := uses F s M ∧ uses (basisRows ι) sᶜ M
  let S := univ.filter fun s : Finset ι => ∃ M, ok s M ∧ M.det ≠ 0
  have mem : (∅ : Finset ι) ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,1,⟨by simp [uses],?_⟩,by simp⟩
    intro i _
    refine ⟨i,?_⟩
    ext j
    simp [eps,Pi.single_apply,Matrix.one_apply,eq_comm]
  obtain ⟨s,hs,top⟩ := exists_max_image S Finset.card ⟨_,mem⟩
  obtain ⟨M,hm,ne⟩ := (mem_filter.mp hs).2
  have f : Set.Finite {N : Sq ι | ok s N} := by
    have hf : (basisRows ι).Finite := Set.finite_range _
    apply ((Set.Finite.pi (fun _ : ι => fin.union hf)).image Matrix.of).subset
    intro N hn
    refine ⟨N.row, ?_, rfl⟩
    intro i _
    by_cases hi : i ∈ s
    · exact Or.inl (hn.1 i hi)
    · exact Or.inr (hn.2 i (mem_compl.mpr hi))
  obtain ⟨N,hN,best⟩ := Set.Finite.exists_maximalFor (fun M : Sq ι => |M.det|) _ f ⟨M,hm⟩
  have b : ∀ P, ok s P → |P.det| ≤ |N.det| := by
    intro P hp
    exact le_of_not_gt fun lt => lt.not_ge (best hp lt.le)
  have nz := lt_of_lt_of_le (abs_pos.mpr ne) (b M hm)
  exact ⟨s,N,abs_pos.mp nz,hN.1,hN.2,fun t P a d e =>
    top t (mem_filter.mpr ⟨mem_univ _,P,⟨a,d⟩,e⟩),fun P a d => b P ⟨a,d⟩⟩

omit [Fintype ι] in
lemma keep {F : Set (Vec ι)} {s : Finset ι} {M : Sq ι} {i : ι}
    (h : uses F s M) (hi : i ∉ s) (x : Vec ι) : uses F s (M.updateRow i x) := by
  intro j hj
  rw [updateRow_ne (show j ≠ i by grind)]
  exact h j hj

omit [Fintype ι] in
lemma put {F : Set (Vec ι)} {s : Finset ι} {M : Sq ι} {i : ι} {x : Vec ι}
    (h : uses F s M) (hx : x ∈ F) : uses F (insert i s) (M.updateRow i x) := by
  intro j hj
  by_cases e : j = i
  · simpa [e]
  rw [updateRow_ne e]
  exact h j ((mem_insert.mp hj).resolve_left e)

lemma canFill {F : Set (Vec ι)} {s : Finset ι} {M : Sq ι} (h : uses F s M)
    (ne : M.det ≠ 0) :
    ∃ N, uses F s N ∧ uses (basisRows ι) sᶜ N ∧ N.det ≠ 0 := by
  suffices ∀ t : Finset ι, t ⊆ sᶜ → ∃ N, uses F s N ∧ uses (basisRows ι) t N ∧ N.det ≠ 0 from
    this _ (by rfl)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨M,h,by simp [uses],ne⟩
  | @insert i t hi ih =>
    intro sub
    obtain ⟨a,b⟩ := insert_subset_iff.mp sub
    obtain ⟨N,d,e,f⟩ := ih b
    have nz : dualRow N i ≠ 0 := by
      intro bad; apply f; rw [← diagDual N i,bad,dotProduct_zero]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    exact ⟨_,keep d (mem_compl.mp a) (eps j), put e ⟨j,rfl⟩,by rw [updateDet,eps_dot]; exact hj⟩

lemma more {F : Set (Vec ι)} {s : Finset ι} {M : Sq ι}
    (h : uses F s M) (top : ∀ t N, uses F t N → uses (basisRows ι) tᶜ N →
      N.det ≠ 0 → t.card ≤ s.card) (i : ι) (hi : i ∉ s) :
    vanishes F (dualRow M i) := by
  intro f hf
  rw [← updateDet]
  by_contra bad
  obtain ⟨N,a,b,c⟩ := canFill (put h hf) bad
  have := top _ N a b c
  simp [hi] at this

lemma frame (F : Set (Vec ι)) (fin : F.Finite) (m : ℕ) (h : cap F m) :
    ∃ (J : Finset ι) (u : ι → Vec ι), Fintype.card ι ≤ m + J.card ∧ Chart F J u := by
  classical
  obtain ⟨s,M,ne,a,c,top,best⟩ := maxRows F fin
  have ex (i : ι) : ∃ k, i ∈ sᶜ → eps k = M i := by
    by_cases hi : i ∈ sᶜ
    · obtain ⟨k,hk⟩ := c i hi
      exact ⟨k,fun _ => hk⟩
    exact ⟨i,by simp [hi]⟩
  choose k hk using ex
  have pair (i j : ι) (hi : i ∈ sᶜ) :
      dualRow M j (k i) = if i = j then M.det else 0 := by
    rw [← eps_dot (k i) (dualRow M j), hk i hi]
    split
    · subst i; exact diagDual M _
    · exact offDual M (by assumption)
  have inj : Set.InjOn k ↑sᶜ := by
    intro i hi j hj e
    by_contra bad
    have b := pair i j hi
    rw [ite_eq_right bad,e,pair j j hj,ite_eq_left rfl] at b
    exact ne b
  let J := sᶜ.image k
  have ex' (j : ι) : ∃ i, j ∈ J → i ∈ sᶜ ∧ k i = j := by
    by_cases hj : j ∈ J
    · obtain ⟨i,hi,e⟩ := mem_image.mp hj
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    exact ⟨j,by simp [hj]⟩
  choose g hg using ex'
  refine ⟨J,fun j => M.det⁻¹ • dualRow M (g j),?_,?_,?_,?_⟩
  · have := h s M a ne
    rw [show J.card = _ from card_image_iff.mpr inj,card_compl]; omega
  · intro j hj f hf
    rw [dotProduct_smul,more a top _ (mem_compl.mp (hg j hj).1) f hf,smul_zero]
  · intro j hj i
    have hj' := (hg j hj).1
    have b := best _ (keep a (mem_compl.mp hj') (eps i)) (by
      intro r hr
      by_cases e : r = g j
      · rw [e,updateRow_self]; exact ⟨i,rfl⟩
      rw [updateRow_ne e]; exact c r hr)
    rw [updateDet,eps_dot] at b
    simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv]
    exact inv_mul_le_iff₀ (abs_pos.mpr ne) |>.mpr (by simpa using b)
  · intro j hj i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    simp only [Pi.smul_apply,smul_eq_mul,pair p _ hp]
    have iff : k p = j ↔ p = g j := by
      obtain ⟨hg',eq⟩ := hg j hj
      exact ⟨fun e => inj hp hg' (e.trans eq.symm),fun e => by rw [e,eq]⟩
    simp [iff,ne]

/-- Change the selected coordinate columns to the small directions of a chart. -/
def chartMat (J : Finset ι) (u : ι → Vec ι) : Sq ι :=
  Matrix.of fun i j => if j ∈ J then u j i else eps j i

theorem chart_det {F : Set (Vec ι)} {J : Finset ι} {u : ι → Vec ι}
    (c : Chart F J u) : (chartMat J u).det = 1 := by
  induction J using Finset.induction_on with
  | empty =>
    have e : chartMat ∅ u = 1 := by ext i j; simp [chartMat,eps,Pi.single_apply,Matrix.one_apply]
    rw [e,det_one]
  | @insert a J ha ih =>
    have sub := chartRestrict c (subset_insert a J)
    have e : chartMat (insert a J) u = (chartMat J u).updateCol a
        (fun k => ∑ i, u a i • chartMat J u k i) := by
      ext k j
      by_cases hj : j = a
      · subst j
        rw [updateCol_self]
        simp only [chartMat,of_apply,mem_insert_self,ite_true]
        rw [Finset.sum_eq_single k]
        · by_cases hk : k ∈ J
          · rw [c.unit a (by simp) k (by simp [hk]),ite_eq_right (show k ≠ a by grind)]
            simp
          simp [hk,eps]
        · intro i _ hi
          by_cases h : i ∈ J
          · rw [c.unit a (by simp) i (by simp [h]),ite_eq_right (show i ≠ a by grind)]
            simp
          simp [h,eps,Ne.symm hi]
        · simp
      rw [updateCol_ne hj]
      simp [chartMat,hj]
    rw [e, det_updateCol_sum,ih sub,c.unit a (by simp) a (by simp)]
    simp

theorem det_le (M : Sq ι) (a b : ι → ℝ) (_ha : ∀ i, 0 ≤ a i) (_hb : ∀ i, 0 ≤ b i)
    (h : ∀ i j, |M i j| ≤ a i * b j) :
    |M.det| ≤ Fintype.card (Equiv.Perm ι) * (∏ i, a i) * ∏ j, b j := by
  rw [det_apply',mul_assoc]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro σ _
  have es : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
    exact_mod_cast (Int.units_eq_one_or (Equiv.Perm.sign σ)).elim
      (fun h => by simp [h] : _ → |(Equiv.Perm.sign σ : ℤ)| = 1) (fun h => by simp [h])
  rw [abs_mul,es,one_mul,Finset.abs_prod]
  calc
    _ ≤ ∏ j, a (σ j)*b j := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => h (σ j) j)
    _ = _ := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ]

theorem volume {F : Set (Vec ι)} {J : Finset ι} {u : ι → Vec ι} (c : Chart F J u)
    (M : Sq ι) (a : ι → ℝ) (y : ℝ) (ha : ∀ i, 0 ≤ a i) (hy : 0 < y)
    (big : ∀ i j, |M i j| ≤ a i)
    (little : ∀ i j, j ∈ J → |M i ⬝ᵥ u j| * y ≤ a i) :
    |M.det| * y^J.card ≤ Fintype.card (Equiv.Perm ι) * ∏ i, a i := by
  have e := det_le (M*chartMat J u) a (fun j => if j ∈ J then y⁻¹ else 1) ha
    (by intro j; split <;> positivity) (by
      intro i j
      by_cases hj : j ∈ J
      · simp only [Matrix.mul_apply,chartMat,of_apply,hj,ite_true,← div_eq_mul_inv]
        exact (le_div_iff₀ hy).mpr (little i j hj)
      simpa [Matrix.mul_apply,chartMat,hj,eps,Pi.single_apply] using big i j)
  rw [det_mul,chart_det c,mul_one,prod_ite_mem,univ_inter,prod_const,inv_pow,
    ← div_eq_mul_inv] at e
  exact (le_div_iff₀ (by positivity)).mp e

def sep (F : Set (Vec ι)) (J : Finset ι) (u : ι → Vec ι) (C : ℝ) :=
  ∀ w, vanishes F w → ∀ i, ∃ v : Vec ι, (∀ k, |v k| ≤ C) ∧
    (∀ j ∈ J, v ⬝ᵥ u j = 0) ∧ v ⬝ᵥ w = w i

def smallRow (J : Finset ι) (u : ι → Vec ι) (C : ℝ) : Set (Vec ι) :=
  {v | (∀ i, |v i| ≤ C) ∧ ∀ j ∈ J, v ⬝ᵥ u j = 0}

lemma completeRows (F : Set (Vec ι)) (fin : F.Finite) (integ : ∀ f ∈ F, integral f)
    (J : Finset ι) (u : ι → Vec ι) (C : ℝ) (hs : sep F J u C) :
    ∃ (s : Finset ι) (M : Sq ι), uses F s M ∧ uses (smallRow J u C) sᶜ M ∧ 1 ≤ |M.det| := by
  obtain ⟨s,M,ne,a,b,top,_⟩ := maxRows F fin
  have hdet : 1 ≤ |M.det| := by
    apply detGap _ _ ne
    intro i
    by_cases hi : i ∈ s
    · exact integ _ (a _ hi)
    obtain ⟨j,hj⟩ := b i (mem_compl.mpr hi)
    rw [← hj]
    intro k
    refine ⟨if k = j then 1 else 0,?_⟩
    simp [eps,Pi.single_apply]
  suffices ∀ t : Finset ι, t ⊆ sᶜ → ∃ N, uses F s N ∧ uses (smallRow J u C) t N ∧
      (∀ i ∉ t, N i = M i) ∧ N.det = M.det by
    obtain ⟨N,a',b',_,e⟩ := this sᶜ (by rfl)
    exact ⟨s,N,a',b',by rwa [e]⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨M,a,by simp [uses],by simp⟩
  | @insert i t hi ih =>
    intro sub
    obtain ⟨h,su⟩ := insert_subset_iff.mp sub
    obtain ⟨N,d,e,f,g⟩ := ih su
    obtain ⟨j,hj⟩ := b i h
    obtain ⟨v,hv,hu,hw⟩ := hs _ (more d top i (mem_compl.mp h)) j
    refine ⟨_,keep d (mem_compl.mp h) v,put e ⟨hv,hu⟩,?_,?_⟩
    · intro k hk
      rw [updateRow_ne (by grind : k ≠ i),f k (by grind)]
    · rw [updateDet,hw,← eps_dot j (dualRow N i),hj,← f i hi,diagDual,g]

def fac (ι : Type) [Fintype ι] [DecidableEq ι] (C : ℝ) :=
  (Fintype.card (Equiv.Perm ι) : ℝ)*C^Fintype.card ι

/-- Rectangular integer volume bound, including deficient column rank. -/
theorem squeeze {R : Set (Vec ι)} {J : Finset ι} {u : ι → Vec ι}
    (c : Chart R J u) (F : Set (Vec ι)) (fin : F.Finite) (integ : ∀ f ∈ F, integral f)
    {C H Q : ℝ} (hc : 0 ≤ C) (hh : 1 ≤ H) (hq : 0 < Q)
    (hs : sep F J u C) (bound : ∀ f ∈ F, ∀ i, |f i| ≤ C*H)
    (tiny : ∀ f ∈ F, ∀ j ∈ J, |f ⬝ᵥ u j| * Q ≤ C)
    (k : ℕ) (rk : cap F k) :
    (H*Q)^J.card ≤ fac ι C * H^k := by
  obtain ⟨s,M,a,b,g⟩ := completeRows F fin integ J u C hs
  have hH : 0 < H := by linarith
  have key := volume c M (fun i => C * (if i ∈ s then H else 1)) (H*Q)
    (by intro i; split <;> positivity) (by positivity) (by
      intro i j
      split
      · exact bound _ (a i ‹_›) j
      · rw [mul_one]; exact (b i (by simpa)).1 j) (by
      intro i j hj
      split
      · rw [mul_comm H Q,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (tiny _ (a i ‹_›) j hj) hH.le
      · rw [(b i (by simpa)).2 j hj,abs_zero,zero_mul,mul_one]; exact hc)
  rw [prod_mul_distrib,prod_const,card_univ,prod_ite_mem,univ_inter,prod_const,
    ← mul_assoc] at key
  have hsk := rk s M a (fun e => by norm_num [e] at g)
  refine le_trans (le_mul_of_one_le_left (by positivity) g) (key.trans ?_)
  unfold fac
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh hsk) (by positivity)

end Saving
end

/-! ## Tensor contractions and the generic height obstruction -/
set_option linter.unusedSectionVars false
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Ten (ι : Type) := ι → ι → Vec ι

def rows (A : Ten ι) := Set.range fun yz : ι × ι => A yz.1 yz.2

lemma rowMem (A : Ten ι) (y z : ι) : A y z ∈ rows A := ⟨(y,z),rfl⟩

def diag (d : Vec ι) : Ten ι := fun y z => if y = z then d z • eps z else 0

def bound (T : Ten ι) (C : ℝ) := ∀ y z i, |T y z i| ≤ C

def sym (T : Ten ι) := ∀ y z i, T y z i = T i z y

def conv (T : Ten ι) (x : Vec ι) (z : ι) : Vec ι := fun y => T y z ⬝ᵥ x

def model (T A B E : Ten ι) (Q : ℝ) :=
  ∀ y z, A y z = (T y z + E y z) + Q • B y z

def integerRows (B : Ten ι) := ∀ y z, integral (B y z)

def D (ι : Type) [Fintype ι] := (Fintype.card ι : ℝ)

theorem dot_le {x y : Vec ι} {C H : ℝ} (hx : ∀ i, |x i| ≤ C) (hy : ∀ i, |y i| ≤ H) :
    |x ⬝ᵥ y| ≤ D ι * (C*H) := by
  rw [dotProduct,D]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))

lemma conv_swap (A : Ten ι) (sa : sym A) (u v : Vec ι) (z : ι) :
    conv A u z ⬝ᵥ v = conv A v z ⬝ᵥ u := by
  simp only [conv,dotProduct,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sa j z i]; ring

def strong (T : Ten ι) (d : ℝ) := ∀ w : Vec ι, ∀ i,
  (∀ k, |w k| ≤ 1) → |w i| = 1 → ∃ z, d ≤ |conv T w z ⬝ᵥ w|

lemma scaleSep {J : Finset ι} {u : ι → Vec ι} {F : Set (Vec ι)}
    {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ w : Vec ι, vanishes F w → ∀ i, (∀ k, |w k| ≤ 1) → |w i| = 1 →
      ∃ v : Vec ι, (∀ k, |v k| ≤ C * |v ⬝ᵥ w|) ∧
        (∀ j ∈ J, v ⬝ᵥ u j = 0) ∧ v ⬝ᵥ w ≠ 0) : sep F J u C := by
  intro w hw i
  by_cases ew : w = 0
  · exact ⟨0,by simp [hc],by simp,by simp [ew]⟩
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ew
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image univ (fun j => |w j|) ⟨k,mem_univ k⟩
  have nn : w m ≠ 0 := abs_pos.mp ((abs_pos.mpr hk).trans_le (hm k (mem_univ _)))
  let x := (w m)⁻¹ • w
  have sx (k) : |x k| ≤ 1 := by
    simp only [x,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv]
    exact (inv_mul_le_iff₀ (abs_pos.mpr nn)).mpr (by simpa using hm k (mem_univ k))
  obtain ⟨v,b,c,n⟩ := h x (by
    intro f hf; rw [show x = _ from rfl,dotProduct_smul,hw f hf,smul_zero]) m sx (by simp [x,nn])
  refine ⟨(x i / (v ⬝ᵥ x)) • v,?_,?_,?_⟩
  · intro j
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_div,div_mul_eq_mul_div,div_le_iff₀ (abs_pos.mpr n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sx i)).trans (b j)
  · intro j hj; rw [smul_dotProduct,c j hj,smul_zero]
  · have eq : w = w m • x := by simp [x,smul_smul,nn]
    conv_lhs => arg 2; rw [eq]
    conv_rhs => rw [eq]
    rw [dotProduct_smul,smul_dotProduct,Pi.smul_apply]
    simp only [smul_eq_mul]
    field_simp

lemma sepMain {T A B E : Ten ι} {Q δ C : ℝ} {J : Finset ι} {u : ι → Vec ι}
    (sa : sym A) (modelA : model T A B E Q) (c : Chart (rows A) J u)
    (b : bound (T+E) C) (s : strong (T+E) δ) (hd : 0 < δ) (hc : 0 ≤ C) :
    sep (rows B) J u (D ι * C / δ) := by
  apply scaleSep (by unfold D; positivity)
  intro w hw i small eq
  obtain ⟨z,hz⟩ := s w i small eq
  have e : conv (T+E) w z = conv A w z := by
    funext j
    simp only [conv,modelA j z,add_dotProduct,smul_dotProduct,hw _ (rowMem B j z),
      smul_zero,add_zero,Pi.add_apply]
  refine ⟨conv (T+E) w z,?_,?_,abs_pos.mp (hd.trans_le hz)⟩
  · intro k
    have hp : 0 ≤ D ι * C := by unfold D; positivity
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have e' := dot_le (b k z) small
    rw [mul_one] at e'
    exact (mul_le_mul_of_nonneg_right e' hd.le).trans (mul_le_mul_of_nonneg_left hz hp)
  · intro j hj
    rw [e,conv_swap A sa]
    have g : conv A (u j) z = 0 := funext fun y => c.ker j hj _ (rowMem A y z)
    rw [g,zero_dotProduct]

lemma tinyB {T A B E : Ten ι} {Q C : ℝ} {J : Finset ι} {u : ι → Vec ι}
    (a : model T A B E Q) (c : Chart (rows A) J u)
    (b : bound (T+E) C) (hq : 0 < Q) (f) (hf : f ∈ rows B) (j) (hj : j ∈ J) :
    |f ⬝ᵥ u j| * Q ≤ D ι * C := by
  obtain ⟨⟨y,z⟩,rfl⟩ := hf
  have e := c.ker j hj _ (rowMem A y z)
  have g := dot_le (b y z) (c.small j hj)
  rw [a y z,add_dotProduct,smul_dotProduct,smul_eq_mul] at e
  rw [mul_one] at g
  change |B y z ⬝ᵥ u j| * Q ≤ _
  rw [mul_comm,← abs_of_pos hq,← abs_mul,show Q*(B y z ⬝ᵥ u j) = -((T+E) y z ⬝ᵥ u j) from by
    simp only [Pi.add_apply]; linarith,abs_neg]
  exact g

theorem volumeHeight {T A B E : Ten ι} {Q H δ C : ℝ} {m : ℕ}
    (rk : cap (rows A) m) (sa : sym A) (a : model T A B E Q)
    (b : bound (T+E) C) (s : strong (T+E) δ) (hd : 0 < δ) (hc : 0 ≤ C)
    (ib : integerRows B) (bh : bound B H) (hh : 1 ≤ H) (hq : 1 ≤ Q)
    (l : ℕ) (eq : Fintype.card ι = m + l) :
    Q^l ≤ fac ι (1+D ι*C+D ι*C/δ) * H^m := by
  obtain ⟨J,u,j,c⟩ := frame _ (Set.finite_range _) _ rk
  have pos : 0 ≤ D ι*C := by unfold D; positivity
  have pos' : 0 ≤ D ι*C/δ := by positivity
  have cs : sep (rows B) J u (1+D ι*C+D ι*C/δ) := by
    intro w hw i
    obtain ⟨v,r,t,e⟩ := sepMain sa a c b s hd hc w hw i
    exact ⟨v,fun j => (r j).trans (by linarith),t,e⟩
  have hq' : 0 < Q := by linarith
  have hH : 0 < H := by linarith
  have p := squeeze c (rows B) (Set.finite_range _)
    (by rintro _ ⟨⟨y,z⟩,rfl⟩;exact ib y z)
    (by linarith) hh hq' cs (by
      rintro _ ⟨⟨y,z⟩,rfl⟩ i
      exact (bh y z i).trans (le_mul_of_one_le_left hH.le (by linarith)))
    (fun f hf i hi => (tinyB a c b hq' f hf i hi).trans (by linarith))
    (Fintype.card ι) (fun s _ _ _ => card_le_univ s)
  have e := (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hh hq)
    (show l ≤ J.card by omega)).trans p
  rw [mul_pow,eq,pow_add,← mul_assoc,mul_comm (H^l)] at e
  exact le_of_mul_le_mul_right e (by positivity)

def off (B : Ten ι) : Set (Vec ι) := {v | ∃ y z, y ≠ z ∧ v = B y z}
def sel (B : Ten ι) (J : Finset ι) : Set (Vec ι) :=
  off B ∪ (fun j => B j j) '' (J : Set ι)

lemma sel_sub (B : Ten ι) (J : Finset ι) : sel B J ⊆ rows B := by
  rintro v (⟨y,z,_,rfl⟩|⟨j,_,rfl⟩)
  · exact rowMem _ _ _
  exact rowMem _ _ _

lemma sepDiag {A B E : Ten ι} {d : Vec ι} {Q e : ℝ} {J : Finset ι} {u : ι → Vec ι}
    (sa : sym A) (a : model (diag d) A B E Q) (c : Chart (rows A) J u)
    (hd : ∀ i, 1 ≤ |d i|) (he : bound E e) (ep : 0 ≤ e)
    (slow : D ι * (D ι * (D ι * e)) ≤ 1/2) : sep (sel B J) J u 4 := by
  apply scaleSep (by norm_num)
  intro w hw i hw1 hwi
  have hj (j) (h : j ∈ J) : |w j| ≤ D ι * (D ι * e) := by
    have eq := conv_swap A sa w (u j) j
    have z : conv A (u j) j = 0 := funext fun k => c.ker j h _ (rowMem _ k j)
    rw [z,zero_dotProduct] at eq
    have id : conv A w j = (d j * w j) • eps j + conv E w j := by
      ext k
      have zero : B k j ⬝ᵥ w = 0 := by
        apply hw
        by_cases hk : k = j
        · exact Or.inr ⟨j,h,by rw [hk]⟩
        exact Or.inl ⟨k,j,hk,rfl⟩
      simp only [conv,a k j,add_dotProduct,smul_dotProduct,zero,smul_zero,add_zero,
        Pi.add_apply,Pi.smul_apply,diag]
      by_cases hk : k = j
      · simp [hk,smul_dotProduct,eps]
      simp [hk,eps]
    rw [id,add_dotProduct,smul_dotProduct,eps_dot,c.unit j h j h,ite_eq_left rfl,
      smul_eq_mul,mul_one] at eq
    have aux := dot_le (x:=conv E w j) (C:=D ι*e) (by
      intro k;simpa [conv] using dot_le (he k j) hw1) (c.small j h)
    rw [mul_one] at aux
    have den : |d j * w j| ≤ D ι * (D ι * e) := by
      rw [show d j*w j = -(conv E w j ⬝ᵥ u j) by linarith,abs_neg]; exact aux
    rw [abs_mul] at den
    exact (le_mul_of_one_le_left (abs_nonneg _) (hd j)).trans den
  let v : Vec ι := fun k => eps i k - (if k ∈ J then u k i else 0)
  have ev (x : Vec ι) : v ⬝ᵥ x = x i - ∑ j ∈ J, u j i * x j := by
    simp [v,dotProduct,sub_mul,sum_sub_distrib,ite_mul,eps,Pi.single_apply]
  have b : |∑ j ∈ J, u j i * w j| ≤ 1/2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have p := Finset.sum_le_card_nsmul J (fun j => |u j i * w j|) (D ι * (D ι * e))
      (by intro j h;rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (c.small j h i)).trans (hj j h))
    rw [nsmul_eq_mul] at p
    refine p.trans ((mul_le_mul_of_nonneg_right ?_ (by unfold D; positivity)).trans slow)
    unfold D; exact_mod_cast J.card_le_univ
  have lower : 1/2 ≤ |v ⬝ᵥ w| := by
    rw [ev]
    linarith [abs_sub_abs_le_abs_sub (w i) (∑ j ∈ J,u j i*w j)]
  refine ⟨v,?_,?_,abs_pos.mp (by linarith)⟩
  · intro k
    have b₁ : |eps i k| ≤ 1 := by simp [eps,Pi.single_apply]; split <;> norm_num
    have b₂ : |if k ∈ J then u k i else 0| ≤ 1 := by split; exact c.small k ‹_› i; simp
    exact (abs_sub _ _).trans (by linarith)
  · intro j h
    rw [ev,sum_eq_single_of_mem j h]
    · simp [c.unit j h j h]
    intro k hk ne
    simp [c.unit j h k hk,ne]
end Saving
end

/-! ## Selection of output rows and the critical error obstruction -/
set_option linter.unusedSectionVars false
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def full (F : Set (Vec ι)) := ∃ M : Sq ι, uses F univ M ∧ M.det ≠ 0

lemma full_ker {F : Set (Vec ι)} (hf : full F) {w : Vec ι} (hw : vanishes F w) : w = 0 := by
  obtain ⟨M,a,b⟩ := hf
  by_contra h
  exact b (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w,h,funext fun i => hw _ (a i (mem_univ i))⟩)

lemma selectFull {A B E : Ten ι} {d : Vec ι} {Q X e K C : ℝ}
    {J : Finset ι} {u : ι → Vec ι}
    (sa : sym A) (a : model (diag d) A B E Q) (c : Chart (rows A) J u)
    (hd : ∀ i, 1 ≤ |d i|) (he : bound E e) (ep : 0 ≤ e)
    (slow : D ι * (D ι * (D ι * e)) ≤ 1/2)
    (ib : integerRows B) (bh : bound B (C*X)) (b : bound (diag d+E) K)
    (bK : D ι*K ≤ C) (hc : 4 ≤ C) (hx : 1 ≤ X) (hq : 0 < Q)
    (budget : (X*Q)^J.card = X^Fintype.card ι) (large : fac ι C < X) :
    full (sel B J) := by
  have ns := sepDiag sa a c hd he ep slow
  have cs : sep (sel B J) J u C := by
    intro w hw i; obtain ⟨v,r,t,z⟩ := ns w hw i
    exact ⟨v,fun j => (r j).trans hc,t,z⟩
  by_contra nf
  have rk : cap (sel B J) (Fintype.card ι - 1) := by
    intro s M hs ne
    have lt : s.card < univ.card := card_lt_card (ssubset_univ_iff.mpr (fun e =>
      nf ⟨M,e ▸ hs,ne⟩))
    rw [card_univ] at lt
    omega
  have p := squeeze c (sel B J) ((Set.finite_range _).subset (sel_sub B J))
    (fun f hf => by obtain ⟨⟨y,z⟩,rfl⟩ := sel_sub B J hf;exact ib y z)
    (by linarith) hx hq cs (fun f hf => by
      obtain ⟨⟨y,z⟩,rfl⟩ := sel_sub B J hf; exact bh y z)
    (fun f hf i hi => (tinyB a c b hq f (sel_sub B J hf) i hi).trans bK) _ rk
  rw [budget] at p
  have pos : 0 < Fintype.card ι := by
    by_contra! neg
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    exact nf ⟨1,fun i => isEmptyElim i,by simp⟩
  have g : 0 < X := by linarith
  have h := p.trans_lt (mul_lt_mul_of_pos_right large (pow_pos g _))
  rw [← pow_succ',Nat.sub_add_cancel pos] at h
  exact (lt_irrefl _ h)

lemma mixed {B : Ten ι} {J : Finset ι} (rich : full (sel B J)) :
    ∃ s : Finset ι, ∃ M : Sq ι, uses (off B) s M ∧ sᶜ.card ≤ J.card ∧ M.det ≠ 0 := by
  classical
  obtain ⟨M,a,b⟩ := rich
  let s := univ.filter fun i => M i ∈ off B
  refine ⟨s,M,fun i hi => (mem_filter.mp hi).2,?_,b⟩
  have e (i : ι) : ∃ j, i ∈ sᶜ → j ∈ J ∧ B j j = M i := by
    by_cases hi : i ∈ sᶜ
    · have hh : M i ∉ off B := by simpa [s] using hi
      obtain ⟨j,hj,hz⟩ := (a i (mem_univ _)).resolve_left hh
      exact ⟨j,fun _ => ⟨hj,hz⟩⟩
    exact ⟨i,by simp [hi]⟩
  choose k hk using e
  apply card_le_card_of_injOn k (fun i hi => (hk i hi).1)
  intro i hi j hj h
  by_contra ne
  exact b (det_zero_of_row_eq ne ((hk i hi).2.symm.trans (by rw [h,(hk j hj).2])))

lemma replace {F G : Set (Vec ι)} (ker : ∀ w, vanishes F w → vanishes G w → w = 0)
    {s : Finset ι} {M : Sq ι} (hf : uses F s M) (ne : M.det ≠ 0) :
    ∃ N : Sq ι, uses F s N ∧ uses (F ∪ G) univ N ∧ N.det ≠ 0 := by
  suffices ∀ t : Finset ι, t ⊆ sᶜ → ∃ N, uses F s N ∧ uses (F ∪ G) t N ∧ N.det ≠ 0 by
    obtain ⟨N,d,e,g⟩ := this _ (by rfl)
    refine ⟨N,d,fun i _ => ?_,g⟩
    by_cases h : i ∈ s
    · exact Or.inl (d i h)
    exact e i (mem_compl.mpr h)
  intro t
  induction t using Finset.induction_on with
  | empty => exact fun _ => ⟨M,hf,by simp [uses],ne⟩
  | @insert i t hi ih =>
    intro sub
    obtain ⟨a,b⟩ := insert_subset_iff.mp sub
    obtain ⟨N,d,e,g⟩ := ih b
    have hv : ¬ vanishes (F ∪ G) (dualRow N i) := by
      intro k
      have v := ker _ (fun f h => k _ (Or.inl h)) (fun f h => k _ (Or.inr h))
      exact g (by rw [← diagDual N i,v,dotProduct_zero])
    unfold vanishes at hv
    push Not at hv
    obtain ⟨v,hv,r⟩ := hv
    exact ⟨_,keep d (mem_compl.mp a) v,put e hv,by rwa [updateDet]⟩

def compRow (B : Ten ι) (g : Vec ι) (y z : ι) : Vec ι :=
  ∑ i, (B i z y * g i) • B i i

def second (B : Ten ι) (g : Vec ι) := Set.range fun p : ι × ι => compRow B g p.1 p.2

lemma comp_eval (B : Ten ι) (g w : Vec ι) (y z : ι) :
    compRow B g y z ⬝ᵥ w = ∑ i, B i z y * g i * (B i i ⬝ᵥ w) := by
  simp [compRow,sum_dotProduct,smul_dotProduct]

lemma secondKer {B : Ten ι} {g : Vec ι} (gn : ∀ i, g i ≠ 0)
    {J : Finset ι} (rich : full (sel B J))
    (w : Vec ι) (wo : vanishes (off B) w) (ws : vanishes (second B g) w) : w = 0 := by
  apply full_ker rich
  rintro f (hf|⟨j,_,rfl⟩)
  · exact wo _ hf
  have e : ∑ y, (compRow B g y j ⬝ᵥ w) * w y = 0 :=
    sum_eq_zero (fun y _ => by rw [ws _ ⟨(y,j),rfl⟩,zero_mul])
  simp only [comp_eval,Finset.sum_mul] at e
  rw [sum_comm] at e
  have v (i) : (∑ y, B i j y * g i * (B i i ⬝ᵥ w) * w y) =
      (B i j ⬝ᵥ w) * g i * (B i i ⬝ᵥ w) := by
    simp only [dotProduct,Finset.sum_mul]
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [v] at e
  rw [sum_eq_single j] at e
  · simpa [mul_eq_zero,gn j] using e
  · intro i _ hi
    rw [wo _ ⟨i,j,hi,rfl⟩,zero_mul,zero_mul]
  · simp

lemma compInt {B : Ten ι} {g : Vec ι} (ib : integerRows B) (ig : integral g) (y z : ι) :
    integral (compRow B g y z) := by
  intro k
  choose a ha using (fun i => ib i z y)
  choose b hb using (fun i => ib i i k)
  choose c hc using ig
  refine ⟨∑ i, a i * c i * b i,?_⟩
  simp [compRow,ha,hb,hc]

lemma compBound {B : Ten ι} {g : Vec ι} {C X : ℝ}
    (hb : bound B (C*X)) (hg : ∀ i, |g i| ≤ C) (y z k : ι) :
    |compRow B g y z k| ≤ D ι * C^3 * X^2 := by
  have s := dot_le (x := fun i => B i z y*g i) (y := fun i => B i i k)
    (C:=C*X*C) (H:=C*X) (fun i => by
      rw [abs_mul]; exact mul_le_mul (hb i z y) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hb i z y)))
    (fun i => hb i i k)
  convert s using 1
  · simp [compRow,dotProduct]
  ring

lemma offBound {B A E : Ten ι} {d : Vec ι} {J : Finset ι} {u : ι → Vec ι}
    {Q e : ℝ} (hq : 0 < Q) (a : model (diag d) A B E Q)
    (c : Chart (rows A) J u) (he : bound E e) (f) (hf : f ∈ off B) (j) (hj : j ∈ J) :
    |f ⬝ᵥ u j| * Q ≤ D ι * e := by
  obtain ⟨y,z,ne,rfl⟩ := hf
  have eq := c.ker j hj _ (rowMem A y z)
  rw [a,diag,ite_eq_right ne,zero_add,add_dotProduct,smul_dotProduct,smul_eq_mul] at eq
  rw [mul_comm,← abs_of_pos hq,← abs_mul, show Q * (B y z ⬝ᵥ u j) =
      -(E y z ⬝ᵥ u j) by linarith,abs_neg]
  simpa using dot_le (he y z) (c.small j hj)

lemma compSmall {A B E : Ten ι} {d g : Vec ι} {J : Finset ι} {u : ι → Vec ι}
    {Q e C X W k : ℝ} (a : model (diag d) A B E Q)
    (sa : sym A) (c : Chart (rows A) J u) (he : bound E e)
    (hb : bound B (C*X)) (hg : ∀ i, |g i| ≤ C) (gd : ∀ i, g i * d i = k)
    (hk : |k| ≤ C) (be : bound (diag d + E) C) (hc : 0 ≤ C) (hx : 1 ≤ X)
    (hw : 1 ≤ W) (hq : W ≤ Q) (slow : X*e*W ≤ 1) (y z j : ι) (hj : j ∈ J) :
    |compRow B g y z ⬝ᵥ u j| * Q * W ≤ D ι*C^2 + D ι^2*C^2 := by
  have pos : 0 < Q := by linarith
  have pw : 0 < W := by linarith
  have px : 0 < X := by linarith
  have dn : 0 ≤ D ι := by unfold D; positivity
  let b : Vec ι := fun i => B i z y
  let r : Vec ι := fun i => E i i ⬝ᵥ u j
  have line (i) : (B i i ⬝ᵥ u j)*Q = -d i*u j i-r i := by
    have l := c.ker j hj _ (rowMem A i i)
    rw [a,add_dotProduct,add_dotProduct,diag,ite_eq_left rfl,smul_dotProduct,
        smul_dotProduct,eps_dot,smul_eq_mul,smul_eq_mul] at l
    unfold r; linarith
  have eq : (compRow B g y z ⬝ᵥ u j)*Q =
      -(b ⬝ᵥ u j)*k - (fun i => b i * g i) ⬝ᵥ r := by
    rw [comp_eval,sum_mul,dotProduct,neg_mul, Finset.sum_mul,
      ← sum_neg_distrib,dotProduct,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    simp only [b]
    rw [mul_assoc _ (B i i ⬝ᵥ u j),line,← gd i]
    ring
  have sp : ∀ i, |b i| ≤ C*X := fun i => hb i z y
  have eb : |b ⬝ᵥ u j| * Q ≤ D ι * C := by
    have l := c.ker j hj _ (rowMem A y z)
    have id : A y z = (fun i => (diag d+E) i z y) + Q • b := by
      ext i; rw [sa y z i,a]; rfl
    rw [id,add_dotProduct,smul_dotProduct,smul_eq_mul] at l
    rw [mul_comm,← abs_of_pos pos,← abs_mul,show Q * (b ⬝ᵥ u j) =
      -((fun i => (diag d+E) i z y) ⬝ᵥ u j) by linarith,abs_neg]
    simpa using dot_le (x:=fun i => (diag d+E) i z y) (fun i => be i z y) (c.small j hj)
  have ed := dot_le (x:=fun i => b i * g i) (C:=C*X*C) (y:=r) (H:=D ι * e)
    (fun i => by rw [abs_mul];exact mul_le_mul (sp i) (hg i) (abs_nonneg _) (by positivity))
    (fun i => by simpa [r] using dot_le (he i i) (c.small j hj))
  rw [← abs_of_pos pos,← abs_mul,eq]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) pw.le).trans ?_
  rw [add_mul,abs_mul,abs_neg]
  apply add_le_add
  · calc
      _ = |b ⬝ᵥ u j| *W*|k| := by ring
      _ ≤ D ι*C*C := mul_le_mul
        ((mul_le_mul_of_nonneg_left hq (abs_nonneg _)).trans eb) hk (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · refine (mul_le_mul_of_nonneg_right ed pw.le).trans ?_
    convert mul_le_mul_of_nonneg_left slow (show 0 ≤ D ι^2*C^2 by positivity) using 1 <;> ring

def cost (ι : Type) [Fintype ι] (C : ℝ) :=
  C + D ι + D ι*C^3 + (D ι*C^2+D ι^2*C^2)

/-- Quantitative critical error obstruction. -/
theorem errorVolume {A B E : Ten ι} {d g : Vec ι} {J : Finset ι} {u : ι → Vec ι}
    {Q e C X W k : ℝ} (a : model (diag d) A B E Q)
    (sa : sym A) (c : Chart (rows A) J u) (he : bound E e)
    (hb : bound B (C*X)) (hg : ∀ i, |g i| ≤ C) (gd : ∀ i, g i * d i = k)
    (hk : |k| ≤ C) (be : bound (diag d + E) C) (hc : 0 ≤ C) (hx : 1 ≤ X)
    (hw : 1 ≤ W) (hq : W ≤ Q) (slow : X*e*W ≤ 1)
    (ib : integerRows B) (ig : integral g) (gn : ∀ i, g i ≠ 0)
    (rich : full (sel B J)) (budget : (X*Q)^J.card = X^Fintype.card ι) :
    W^J.card ≤ fac ι (cost ι C) := by
  classical
  obtain ⟨s,M,ofM,hs,hM⟩ := mixed rich
  obtain ⟨N,h1,h2,hn⟩ := replace (secondKer gn rich) ofM hM
  have pos : 0 < Q := by linarith
  have pw : 0 < W := by linarith
  have px : 0 < X := by linarith
  have dn : 0 ≤ D ι := by unfold D; positivity
  let R := cost ι C
  have rc : C ≤ R := by unfold R cost; exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right dn) (by positivity)) (by positivity)
  have rd : D ι ≤ R := by unfold R cost; exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_left hc) (by positivity)) (by positivity)
  have rp := hc.trans rc
  let size := fun i => R*X*(if i ∈ sᶜ then X else 1)
  have slim (i) : R*X ≤ size i := le_mul_of_one_le_right (by positivity) (by split <;> linarith)
  have fat (i) (hh : N i ∉ off B) : size i = R*X^2 := by
    have hi : i ∈ sᶜ := mem_compl.mpr (fun h => hh (h1 i h))
    simp only [size,hi,ite_true]; ring
  have intN : ∀ i, integral (N i) := by
    intro i
    rcases h2 i (mem_univ _) with ⟨y,z,_,e⟩|⟨⟨y,z⟩,e⟩
    · rw [e]; exact ib y z
    rw [← e]; exact compInt ib ig y z
  have vol := volume c N size (Q*W*X^2) (fun i => le_trans (by positivity) (slim i))
    (by positivity) (by
      intro i j
      by_cases h : N i ∈ off B
      · obtain ⟨y,z,_,eq⟩ := h
        rw [eq]
        exact (hb y z j).trans ((mul_le_mul_of_nonneg_right rc px.le).trans (slim i))
      obtain ⟨⟨y,z⟩,eq⟩ := (h2 i (mem_univ _)).resolve_left h
      rw [fat i h,← eq]
      apply (compBound hb hg y z j).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold R cost
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
    (by
      intro i j hj
      rw [← mul_assoc,← mul_assoc]
      by_cases h : N i ∈ off B
      · apply le_trans _ (slim i)
        have t := offBound pos a c he _ h j hj
        calc
          _ ≤ D ι * e * W * X^2 := by gcongr
          _ = D ι * X * (X*e*W) := by ring
          _ ≤ D ι * X := mul_le_of_le_one_right (by positivity) slow
          _ ≤ _ := by gcongr
      obtain ⟨⟨y,z⟩,eq⟩ := (h2 i (mem_univ _)).resolve_left h
      rw [fat i h,← eq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (compSmall a sa c he hb hg gd hk be hc hx hw hq slow y z j hj).trans
      exact le_add_of_nonneg_left (by positivity))
  have z := (le_mul_of_one_le_left (by positivity) (detGap N intN hn)).trans vol
  simp only [size,prod_mul_distrib,prod_const,card_univ,prod_ite_mem,univ_inter] at z
  rw [show Q*W*X^2 = W*(X*Q)*X by ring,mul_pow,mul_pow,budget] at z
  have b := pow_le_pow_right₀ hx hs
  apply le_of_mul_le_mul_right (a := X^Fintype.card ι * X^J.card) _ (by positivity)
  unfold fac
  calc
    _ = W^J.card * X^Fintype.card ι * X^J.card := by ring
    _ ≤ _ := z
    _ ≤ (Fintype.card (Equiv.Perm ι):ℝ)*(R^Fintype.card ι * X^Fintype.card ι * X^J.card) := by gcongr
    _ = _ := by unfold R; ring

end Saving
end

/-! ## Divisibility of determinant polynomials and the first nonzero coefficient -/

noncomputable section
open Polynomial
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false
abbrev PM (ι : Type) := Matrix ι ι ℝ[X]
def pencil (A B : Sq ι) (p : ℝ[X] := X) : PM ι :=
  Matrix.of fun i j => p * C (A i j) + C (B i j)

def cut (A B : Sq ι) (s : Finset ι) : Sq ι := Matrix.of fun i => if i ∈ s then A i else B i

lemma pencil_det (A B : Sq ι) (p : ℝ[X]) :
    (pencil A B p).det = ∑ s : Finset ι, p^s.card * C (cut A B s).det := by
  have e := detRowAlternating (R:=ℝ[X]) (n:=ι) |>.toMultilinearMap.map_add_univ
    (fun i j => p*C (A i j)) (fun i j => C (B i j))
  refine e.trans (sum_congr rfl ?_)
  intro s _
  let H := C.mapMatrix (cut A B s)
  have h := det_mul_column (fun i => if i ∈ s then p else 1) H
  rw [prod_ite_mem,univ_inter,prod_const,show H.det = C (cut A B s).det from
      (RingHom.map_det C _).symm] at h
  refine Eq.trans ?_ h
  apply congrArg Matrix.det
  apply Matrix.ext; intro i j
  by_cases hi : i ∈ s
  · simp only [of_apply, Finset.piecewise_eq_of_mem _ _ _ hi]; simp [hi,H,cut]
  · simp only [of_apply, Finset.piecewise_eq_of_notMem _ _ _ hi]; simp [hi,H,cut]

def whole (x : ℝ) := ∃ a : ℤ, x = a

lemma whole_add {a b : ℝ} (ha : whole a) (hb : whole b) : whole (a+b) := by
  obtain ⟨i,rfl⟩ := ha; obtain ⟨j,rfl⟩ := hb; exact ⟨i+j,by simp⟩

lemma whole_mul {a b : ℝ} (ha : whole a) (hb : whole b) : whole (a*b) := by
  obtain ⟨i,rfl⟩ := ha; obtain ⟨j,rfl⟩ := hb; exact ⟨i*j,by simp⟩

lemma whole_sum {α : Type} (s : Finset α) (f : α → ℝ) (h : ∀ i ∈ s, whole (f i)) :
    whole (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact whole_add (h _ (by simp)) (ih (fun j hj => h _ (by simp [hj])))

lemma shiftedWhole (t z : ℝ) (ht : whole t) (hz : whole z) (n k : ℕ) :
    whole (((X - C t)^n*C z).coeff k) := by
  obtain ⟨a,rfl⟩ := ht
  obtain ⟨b,rfl⟩ := hz
  let f := Int.castRingHom ℝ
  refine ⟨(((X - C a)^n*C b).coeff k), ?_⟩
  have h := coeff_map (R:=ℤ) (S:=ℝ) (f:=f) (p := (X - C a)^n*C b) k
  simpa [f] using h

theorem rankRoot (A B : Sq ι) (t : ℝ) (l : ℕ) (ht : whole t)
    (hi : ∀ i, integral (A i)) (hj : ∀ i, integral (B i))
    (rk : cap (Set.range B.row) (Fintype.card ι - l)) (hl : l ≤ Fintype.card ι) :
    ∃ p : ℝ[X], (pencil A B (X - C t)).det = (X-C t)^l*p ∧
      ∀ k, whole (p.coeff k) := by
  let p : ℝ[X] := ∑ s : Finset ι, (X-C t)^(s.card-l) * C (cut A B s).det
  refine ⟨p,?_,?_⟩
  · rw [pencil_det]
    unfold p; rw [mul_sum]
    apply sum_congr rfl
    intro s _
    by_cases ne : (cut A B s).det = 0
    · simp [ne]
    have h := rk sᶜ (cut A B s) (by
      intro i h; exact ⟨i,by funext j; simp [Matrix.row,cut,mem_compl.mp h]⟩) ne
    rw [card_compl] at h
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : l ≤ s.card)]
  · intro k
    unfold p; rw [finsetSum_coeff]
    apply whole_sum
    intro s _
    apply shiftedWhole _ _ ht
    apply detInt
    intro i
    change integral (if i ∈ s then A i else B i); split
    · exact hi _
    · exact hj _

lemma leadingMul {f p : ℝ[X]} {k : ℕ} (h : ∀ j < k, p.coeff j = 0) :
    (f*p).coeff k = f.coeff 0 * p.coeff k := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (0,k) (by simp)]
  rintro ⟨i,j⟩ hij ne
  simp only [mem_antidiagonal] at hij
  dsimp
  rw [h j (by by_contra! he; exact ne (Prod.ext (show i = 0 by omega) (show j = k by omega))),mul_zero]

lemma coeffGap {f p : ℝ[X]} {t : ℝ} {l k : ℕ} (ht : 0 < t)
    (eq : f = (X-C t)^l*p) (hp : ∀ j, whole (p.coeff j))
    (low : ∀ j < k, f.coeff j = 0) (ne : f.coeff k ≠ 0) : t^l ≤ |f.coeff k| := by
  have e : ((X-C t)^l).coeff 0 = (-t)^l := by simp [coeff_zero_eq_eval_zero]
  have small : ∀ j < k, p.coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have q := low j hj
      rw [eq,leadingMul (fun i hi => ih i hi (hi.trans hj)), e] at q
      exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr ht.ne'))
  obtain ⟨z,hz⟩ := hp k
  rw [eq,leadingMul small,e,hz] at ne ⊢
  have hn : z ≠ 0 := by rintro rfl; simp at ne
  rw [abs_mul,abs_pow,abs_neg,abs_of_pos ht]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast Int.one_le_abs hn)

end Saving
end

/-! ## Coefficient bounds for a matrix pencil -/

noncomputable section
open Polynomial
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

lemma pencilCoe (A B : Sq ι) (n : ℕ) :
    (pencil A B X).det.coeff n =
      ∑ s : Finset ι, if s.card = n then (cut A B s).det else 0 := by
  rw [pencil_det,finsetSum_coeff]
  apply sum_congr rfl
  intro s _
  simp [coeff_X_pow,eq_comm]

lemma rescaleOne {M : Sq ι} {a : ι → ℝ} {w : ℝ} {i : ι}
    (ha : ∀ j, 0 ≤ a j) (hw : 1 ≤ w)
    (h : ∀ j k, |M j k| ≤ a j) (g : ∀ k, |M i k| * w ≤ a i) :
    |M.det| * w ≤ Fintype.card (Equiv.Perm ι) * ∏ j, a j := by
  have q := det_le (M.updateRow i (w • M i)) a (fun _ => 1) ha (by simp) (by
    intro j k
    by_cases e : j = i
    · subst j
      simpa [abs_mul,abs_of_nonneg (by linarith : 0 ≤ w),mul_comm] using g k
    simp [updateRow_ne e,h])
  rw [det_updateRow_smul,updateRow_eq_self,abs_mul,abs_of_nonneg (by linarith : 0 ≤ w),
    prod_const_one,mul_one,mul_comm w] at q
  exact q

def overhead (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) :=
  (Fintype.card (Finset ι) : ℝ) * fac ι c

lemma pencilBound {s : Finset ι} {R S : Sq ι} {c x P w Q : ℝ}
    (hc : 0 ≤ c) (hx : 0 < x) (hp : 0 < P) (hw : 1 ≤ w)
    (size : x^s.card = Q^sᶜ.card)
    (top : ∀ i ∈ s, ∀ j, |R i j| ≤ c*x ∧ |S i j| * w ≤ c*x)
    (bot : ∀ i ∉ s, ∀ j, |R i j| ≤ c*P ∧ |S i j| ≤ c*P)
    (k : ℕ) (hk : k < s.card) :
    |(pencil R S X).det.coeff k| * w ≤ overhead ι c * (P*Q)^sᶜ.card := by
  let a := fun i => c * (if i ∈ s then x else 1) * (if i ∈ sᶜ then P else 1)
  have ha (i) : 0 ≤ a i := by unfold a; split_ifs <;> positivity
  have e : (Fintype.card (Equiv.Perm ι) : ℝ) * ∏ i, a i = fac ι c * (P*Q)^sᶜ.card := by
    unfold a fac
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,prod_ite_mem,
       prod_ite_mem,univ_inter,univ_inter,prod_const,prod_const,size,mul_pow]
    ring
  rw [pencilCoe]
  apply le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by linarith : 0 ≤ w))
  rw [sum_mul,overhead,mul_assoc,← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro t _
  rw [← e]
  split
  next eq =>
    obtain ⟨i,his,hit⟩ := Set.not_subset.mp
      (show ¬(s : Set ι) ⊆ (t : Set ι) from fun h => by
        have := card_le_card (show s ⊆ t from h); omega)
    change i ∈ s at his
    change i ∉ t at hit
    apply rescaleOne (i:=i) ha hw
    · intro j k
      by_cases hj : j ∈ s
      · obtain ⟨b,d⟩ := top _ hj k
        have d' := (le_mul_of_one_le_right (abs_nonneg _) hw).trans d
        by_cases ht : j ∈ t <;> simp [cut,a,hj,ht,b,d']
      obtain ⟨b,d⟩ := bot _ hj k
      by_cases ht : j ∈ t <;> simp [cut,a,hj,ht,b,d]
    intro j
    simpa [cut,a,his,hit] using (top i his j).2
  simp only [abs_zero,zero_mul]; exact mul_nonneg (by positivity) (prod_nonneg (fun i _ => ha i))

lemma pencilGap {R S : Sq ι} {t : ℝ} {l : ℕ} (ht : 0 < t) (it : whole t)
    (ir : ∀ i, integral (R i)) (is' : ∀ i, integral (S i))
    (rk : cap (Set.range (t • R + S).row) (Fintype.card ι - l)) (hl : l ≤ Fintype.card ι)
    {n : ℕ} (small : ∀ k < n, |(pencil R S X).det.coeff k| < t^l) :
    ∀ k < n, (pencil R S X).det.coeff k = 0 := by
  have hi (i) : integral ((t • R + S) i) := fun j =>
    whole_add (whole_mul it (ir i j)) (is' i j)
  obtain ⟨p,e,h⟩ := rankRoot R _ t l it ir hi rk hl
  have eq : pencil R (t • R + S) (X-C t) = pencil R S X := by
    apply Matrix.ext; intro i j; simp [pencil]; ring
  rw [eq] at e
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_contra ne
    exact (small k hk).not_ge (coeffGap ht e h (fun j hj => ih _ hj (hj.trans hk)) ne)
end Saving
end

/-! ## Extension to arbitrary rows and transfer of the kernel -/

noncomputable section
open Polynomial
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

lemma extendOne {V M : PM ι} {n : ℕ} {i : ι}
    (inv : (Matrix.of fun j k => (M j k).coeff 0).det ≠ 0)
    (low : ∀ j, ∀ k < n, (V.updateRow i (M j)).det.coeff k = 0) :
    ∀ k < n, V.det.coeff k = 0 := by
  let w := Vᵀ.adjugate i
  have e (v : ι → ℝ[X]) : (V.updateRow i v).det = ∑ j, v j * w j := by
    rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,mulVec,dotProduct_comm]
    rfl
  have z : ∀ k < n, (fun j => (w j).coeff k) = (0 : ι → ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_contra ne
      apply inv
      apply Matrix.exists_mulVec_eq_zero_iff.mp ⟨_,ne,?_⟩
      funext j
      have a := low j k hk
      rw [e,finsetSum_coeff] at a
      change (∑ b, (M j b).coeff 0 * (w b).coeff k) = 0
      refine Eq.trans (Finset.sum_congr rfl ?_) a
      exact fun b _ => (leadingMul (fun d hd => congrFun (ih d hd (hd.trans hk)) b)).symm
  intro k hk
  have a := e (V i)
  rw [updateRow_eq_self] at a
  rw [a,finsetSum_coeff]
  refine sum_eq_zero fun b _ => ?_
  rw [leadingMul (fun d hd => congrFun (z d (hd.trans hk)) b),show (w b).coeff k = 0 from congrFun (z k hk) b,mul_zero]

lemma extendAll {M U : PM ι} {s : Finset ι}
    (inv : (Matrix.of fun j k => (M j k).coeff 0).det ≠ 0)
    (low : ∀ V : PM ι, (∀ i ∈ s, V i = U i) → (∀ i ∉ s, ∃ j, V i = M j) →
      ∀ k < s.card, V.det.coeff k = 0) (V : PM ι) (h : ∀ i ∈ s, V i = U i) :
    ∀ k < s.card, V.det.coeff k = 0 := by
  suffices gen : ∀ t : Finset ι, ∀ Z : PM ι, (∀ i ∈ s, Z i = U i) →
      (∀ i ∉ s, i ∉ t → ∃ j, Z i = M j) → ∀ k < s.card, Z.det.coeff k = 0 from
    gen univ V h (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using low
  | insert i t _ ih =>
    intro Z hz hZ
    by_cases his : i ∈ s
    · exact ih Z hz (fun j hj ht => hZ _ hj (by simp [ht,show j ≠ i from by grind]))
    apply extendOne (i:=i) inv
    intro b
    apply ih
    · intro j hj; rw [updateRow_ne (show j ≠ i by grind)]; exact hz j hj
    intro j hj ht
    by_cases e : j = i
    · exact ⟨b,by simp [e]⟩
    rw [updateRow_ne e]
    exact hZ _ hj (by simp [ht,e])

lemma purePower {R S : Sq ι} {s : Finset ι}
    (bot : ∀ i ∉ s, R i = 0)
    (low : ∀ k < s.card, (pencil R S X).det.coeff k = 0) :
    (pencil R S X).det = X^s.card * C (cut R S s).det := by
  ext k
  by_cases hk : k < s.card
  · simp [low k hk,coeff_X_pow,ne_of_lt hk]
  rw [pencilCoe,Finset.sum_eq_single_of_mem s (mem_univ _),coeff_mul_C,coeff_X_pow]
  · by_cases e : k = s.card <;> simp [e,eq_comm]
  intro t _ ne
  split
  next eq =>
    have ns : ¬ t ⊆ s := fun sub => ne (eq_of_subset_of_card_le sub (by omega))
    obtain ⟨i,hi,his⟩ := Finset.not_subset.mp ns
    exact det_eq_zero_of_row_eq_zero i (by intro j; simp [cut,hi,bot i his])
  rfl

lemma evalPencil {R S : Sq ι} (t : ℝ) :
    eval t (pencil R S X).det = (t • R + S).det := by
  change evalRingHom t _ = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det; apply Matrix.ext; intro i j
  simp [pencil]; ring

lemma transfer {R S : Sq ι} {s : Finset ι} {t : ℝ} (ht : 0 < t)
    (low : ∀ V : PM ι, (∀ i ∈ s, V i = pencil R S X i) →
      ∀ k < s.card, V.det.coeff k = 0)
    {u : Vec ι} (ker : ∀ i ∈ s, (t • R + S) i ⬝ᵥ u = 0)
    {M : Sq ι} (base : ∀ i ∈ s, M i = R i) (ne : M.det ≠ 0) :
    ∀ i ∈ s, M i ⬝ᵥ u = 0 := by
  intro i hi
  by_contra hn
  have nu : u ≠ 0 := fun h => hn (by simp [h])
  let A := Matrix.of fun j => if j ∈ s then R j else (0 : Vec ι)
  let B := Matrix.of fun j => if j ∈ s then S j else
     M j - ((M j ⬝ᵥ u)/(M i ⬝ᵥ u)) • M i
  have a := purePower (R:=A) (S:=B) (s:=s) (by
    intro j hj; funext k; simp [A,hj]) (low _ (by intro j hj; funext k; simp [pencil,A,B,hj]))
  have z : (t • A + B).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp ⟨u,nu,?_⟩
    funext j
    change (t • A + B) j ⬝ᵥ u = 0
    by_cases hj : j ∈ s
    · rw [show (t • A + B) j = (t • R + S) j by funext k; simp [A,B,hj]]
      exact ker _ hj
    rw [show (t • A + B) j = M j - ((M j ⬝ᵥ u)/(M i ⬝ᵥ u)) • M i by
       funext k; simp [A,B,hj]]
    rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  have eq := congrArg (Polynomial.eval t) a
  rw [evalPencil,z,eval_mul,eval_pow,eval_X,eval_C] at eq
  have hh : (cut A B s).det = 0 := (mul_eq_zero.mp eq.symm).resolve_left (by positivity)
  apply ne
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hh
  apply Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv,?_⟩
  have h (j) : cut A B s j ⬝ᵥ v = 0 := congrFun hz j
  have r (j) (hj : j ∈ s) : M j ⬝ᵥ v = 0 := by
    rw [show M j = cut A B s j by funext k; simp [cut,A,hj,base j hj]]
    exact h j
  funext j
  by_cases hj : j ∈ s
  · exact r _ hj
  have b := h j
  rw [show cut A B s j = M j - ((M j ⬝ᵥ u)/(M i ⬝ᵥ u)) • M i by funext k; simp [cut,B,hj],
    sub_dotProduct,smul_dotProduct,r i hi,smul_zero,sub_zero] at b
  exact b

end Saving
end

/-! ## Recovery of all off-diagonal rows -/

noncomputable section
open Polynomial
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

lemma exchangeRow {M : Sq ι} (hM : M.det ≠ 0) {v : Vec ι} (hv : v ≠ 0) :
    ∃ i, (M.updateRow i v).det ≠ 0 := by
  by_contra! hn
  have h : Mᵀ.adjugate *ᵥ v = 0 := by
    funext i; specialize hn i; rw [updateDet,dotProduct_comm] at hn
    exact hn
  have e := congrArg (fun w => Mᵀ *ᵥ w) h
  simp only [mulVec_mulVec,mul_adjugate,det_transpose,smul_mulVec,one_mulVec,mulVec_zero] at e
  exact hv ((smul_eq_zero.mp e).resolve_left hM)

lemma insertBase {F : Set (Vec ι)} {m : ℕ} (hm : 1 ≤ m)
    {s : Finset ι} {M : Sq ι} (base : uses F s M) (ne : M.det ≠ 0) (h : m ≤ s.card)
    {v : Vec ι} (hv : v ∈ F) (nz : v ≠ 0) :
    ∃ t : Finset ι, ∃ N : Sq ι, t.card = m ∧ uses F t N ∧ N.det ≠ 0 ∧ ∃ i ∈ t, N i = v := by
  obtain ⟨i,hi⟩ := exchangeRow ne nz
  have h' : m ≤ (insert i s).card := h.trans (card_le_card (subset_insert _ _))
  obtain ⟨t,a,b,c⟩ := exists_subsuperset_card_eq
    (show {i} ⊆ insert i s by simp) (by simpa using hm) h'
  exact ⟨t,_,c,fun j hj => put base hv j (b hj),hi,i,a (by simp),by simp⟩

lemma capScaled {A : Ten ι} {p : ℝ} {m : ℕ} (rk : cap (rows A) m) (hp : p ≠ 0) :
    cap (rows (p • A)) m := by
  intro s M h hn
  apply rk s (p⁻¹ • M)
  · intro i hi; obtain ⟨⟨y,z⟩,e⟩ := h i hi
    change p • A y z = M i at e
    change p⁻¹ • M i ∈ rows A
    rw [← e,inv_smul_smul₀ hp]; exact rowMem A y z
  rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp)) hn

def diagonalRows (N : Ten ι) : Sq ι := Matrix.of fun i => N i i

structure PencilData (A B N : Ten ι) (p Q x c w : ℝ) (m l : ℕ) : Prop where
  pp : 0 < p
  qp : 0 < Q
  xp : 0 < x
  cp : 0 ≤ c
  wp : 1 ≤ w
  cost : overhead ι c < w
  grid : whole (p*Q)
  size : x^m = Q^l
  dim : Fintype.card ι = m+l
  intB : integerRows B
  intN : integerRows N
  sys : ∀ y z, (p*Q) • B y z + N y z = p • A y z
  rk : cap (rows A) m
  inv : (diagonalRows N).det ≠ 0
  top : ∀ y z, y ≠ z → ∀ j, |B y z j| ≤ c*x ∧ |N y z j| * w ≤ c*x
  bot : ∀ i j, |B i i j| ≤ c*p ∧ |N i i j| ≤ c*p

variable {A B N : Ten ι} {p Q x c w : ℝ} {m l : ℕ}
lemma lowActual (a : PencilData A B N p Q x c w m l)
    {s : Finset ι} (hs : s.card = m) (f g : ι → ι) (dif : ∀ i ∈ s, f i ≠ g i)
    (same : ∀ i ∉ s, f i = g i) :
    ∀ k < s.card, (pencil (Matrix.of fun i => B (f i) (g i))
      (Matrix.of fun i => N (f i) (g i)) X).det.coeff k = 0 := by
  let R := Matrix.of fun i => B (f i) (g i)
  let S := Matrix.of fun i => N (f i) (g i)
  have h := a.dim
  have hl : sᶜ.card = l := by rw [card_compl]; omega
  have ht := mul_pos a.pp a.qp
  apply pencilGap (R:=R) (S:=S) (l:=l) ht a.grid (fun _ => a.intB _ _) (fun _ => a.intN _ _)
  · rw [show Fintype.card ι - l = m by omega]
    intro t M mt ne
    apply capScaled a.rk a.pp.ne' t M _ ne
    intro i hi
    obtain ⟨j,hj⟩ := mt i hi
    exact ⟨(f j,g j),(a.sys _ _).symm.trans hj⟩
  · omega
  intro k hk
  have b := pencilBound (R:=R) (S:=S) (s:=s) a.cp a.xp a.pp a.wp
    (by rw [hs,hl]; exact a.size : x^s.card = Q^sᶜ.card)
    (fun i hi => a.top _ _ (dif i hi))
    (fun i hi j => by simp only [R,S,of_apply,same i hi]; exact a.bot _ _) k hk
  rw [hl] at b
  apply lt_of_mul_lt_mul_right _ (by linarith [a.wp] : 0 ≤ w)
  exact b.trans_lt ((mul_lt_mul_of_pos_right a.cost (pow_pos ht _)).trans_eq (mul_comm _ _))

theorem offKernel (a : PencilData A B N p Q x c w m l)
    (hm : 1 ≤ m) {J : Finset ι} (rich : full (sel B J)) (hj : J.card = l)
    {u : Vec ι} (ker : vanishes (rows A) u) : vanishes (off B) u := by
  intro v hv
  by_cases nz : v = 0
  · simp [nz]
  obtain ⟨s₀,M₀,base₀,h₀,ne₀⟩ := mixed rich
  rw [card_compl] at h₀
  have dim := a.dim
  obtain ⟨s,M,hs,base,ne,i,hi,vi⟩ := insertBase hm base₀ ne₀ (by omega) hv nz
  have ch (j) : ∃ y z, j ∈ s → y ≠ z ∧ M j = B y z := by
    by_cases h : j ∈ s
    · obtain ⟨y,z,r⟩ := base _ h; exact ⟨y,z,fun _ => r⟩
    exact ⟨j,j,by simp [h]⟩
  choose f g e using ch
  let R := Matrix.of fun j => B (f j) (g j)
  let S := Matrix.of fun j => N (f j) (g j)
  let Dp := pencil (diagonalRows B) (diagonalRows N) X
  have inv : (Matrix.of fun i j => (Dp i j).coeff 0).det ≠ 0 := by
    convert a.inv using 2
    apply Matrix.ext; intro b d; simp [Dp,pencil,coeff_zero_eq_eval_zero]
  have low (V : PM ι) (h : ∀ j ∈ s, V j = pencil R S X j)
      (b : ∀ j ∉ s, ∃ t, V j = Dp t) : ∀ k < s.card, V.det.coeff k = 0 := by
    have r (j) : ∃ t, j ∉ s → V j = Dp t := by
      by_cases hj : j ∈ s
      · exact ⟨j,by simp [hj]⟩
      obtain ⟨t,ht⟩ := b _ hj; exact ⟨t,fun _ => ht⟩
    choose t ht using r
    let y := fun j => if j ∈ s then f j else t j
    let z := fun j => if j ∈ s then g j else t j
    have val : V = pencil (Matrix.of fun j => B (y j) (z j))
        (Matrix.of fun j => N (y j) (z j)) X := by
      apply Matrix.ext; intro j d
      by_cases hj : j ∈ s
      · rw [h _ hj]; simp [pencil,R,S,y,z,hj]
      rw [ht _ hj]; simp [pencil,Dp,diagonalRows,y,z,hj]
    rw [val]
    exact lowActual a hs y z (by intro j hj; simpa [y,z,hj] using (e j hj).1)
      (by intro j hj; simp [y,z,hj])
  have z (j) (_ : j ∈ s) : ((p*Q) • R + S) j ⬝ᵥ u = 0 := by
    change ((p*Q) • B (f j) (g j) + N (f j) (g j)) ⬝ᵥ u = 0
    rw [a.sys,smul_dotProduct,ker _ (rowMem _ _ _),smul_zero]
  rw [← vi]
  exact transfer (mul_pos a.pp a.qp) (extendAll inv low) z (fun j h => (e _ h).2) ne i hi
end Saving
end

/-! ## Rowwise removal of powers of two and invertibility modulo two -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

lemma divideTwo {z : ℤ} {n : ℕ} (nz : z ≠ 0) (lt : |z| < (2 : ℤ)^n) :
    ∃ a b d : ℤ, a ≠ 0 ∧ z = a*(2*b+1) ∧ (2:ℤ)^n = a*(2*d) := by
  induction n generalizing z with
  | zero => rw [pow_zero] at lt; exact False.elim (lt.not_ge (Int.one_le_abs nz))
  | succ n ih =>
    rw [pow_succ'] at lt ⊢
    rcases Int.even_or_odd z with ⟨y,rfl⟩ | ⟨b,rfl⟩
    · rw [← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℤ)<2)] at lt
      obtain ⟨a,b,d,ne,e,h⟩ := ih (show y ≠ 0 by rintro rfl; simp at nz) (by omega)
      exact ⟨2*a,b,d,by simp [ne],by rw [e];ring,by rw [h];ring⟩
    exact ⟨1,b,2^n,by simp,by ring,by ring⟩

lemma oddDet (U : Matrix ι ι ℤ) : ((2:ℤ) • U + 1).det ≠ 0 := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom _
  intro eq
  have a := congrArg f eq
  rw [RingHom.map_det,map_zero] at a
  have h : f.mapMatrix ((2:ℤ) • U + 1) = 1 := by
    have : (2 : ZMod 2) = 0 := by decide
    change f.mapMatrix _ = 1
    rw [map_add,map_one]
    suffices f.mapMatrix ((2:ℤ) • U) = 0 by rw [this,zero_add]
    apply Matrix.ext; intro i j
    change ((2* U i j : ℤ) : ZMod 2) = 0
    simp [this]
  change (f.mapMatrix _).det = 0 at a
  rw [h,det_one] at a; exact one_ne_zero a

lemma parityDet {M : Sq ι} {n : ℕ} {z : Vec ι} (h : ∀ i, integral (M i))
    (hz : integral z) (nz : ∀ i, z i ≠ 0) (lt : ∀ i, |z i| < (2 : ℝ)^n) :
    ((2:ℝ)^n • M + Matrix.diagonal z).det ≠ 0 := by
  choose T hT using h
  choose v hv using hz
  have e (i) := divideTwo (n:=n) (z:=v i) (by
    have := nz i; rw [hv] at this; exact_mod_cast this)
    (by have := lt i; rw [hv] at this; exact_mod_cast this)
  choose a b d ha hb hd using e
  let U := Matrix.of fun i j => d i * T i j + (if i=j then b i else 0)
  let W := (2:ℤ) • U + 1
  let f := Int.castRingHom ℝ
  have r : (2:ℝ)^n • M + Matrix.diagonal z =
      Matrix.of fun i j => (a i:ℝ) * f.mapMatrix W i j := by
    apply Matrix.ext; intro i j
    have p : (2:ℝ)^n = (a i:ℝ) * (2*(d i:ℝ)) := by exact_mod_cast hd i
    by_cases hj : i=j
    · subst j; simp [p,hT,hv,hb,f,W,U]; ring
    simp [p,hT,f,W,U,hj,Matrix.one_apply]; ring
  rw [r,det_mul_column,← RingHom.map_det]
  apply mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast ha i))
  change (W.det : ℝ) ≠ 0
  exact_mod_cast (show W.det ≠ 0 from oddDet U)

lemma diagInvertible {N E : Ten ι} {p e : ℝ} {d : Vec ι}
    (hN : N = p • (diag d + E)) (hp : 0 < p)
    (hd : ∀ i, 1 ≤ |d i|) (he : bound E e) (hs : D ι * e < 1) :
    (diagonalRows N).det ≠ 0 := by
  intro hn
  obtain ⟨u,hu,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  obtain ⟨i,_,hm⟩ := univ.exists_max_image (fun i => |u i|) ⟨j,mem_univ _⟩
  have pos := lt_of_lt_of_le (abs_pos.mpr (show u j ≠ 0 from hj)) (hm _ (mem_univ j))
  have a : (p • (d i • eps i + E i i)) ⬝ᵥ u = 0 := by
    have : N i i ⬝ᵥ u = 0 := congrFun ker i
    simpa only [hN,Pi.smul_apply,Pi.add_apply,diag,ite_true] using this
  rw [smul_dotProduct,smul_eq_mul,mul_eq_zero] at a
  have b := a.resolve_left hp.ne'
  rw [add_dotProduct,smul_dotProduct,eps_dot,smul_eq_mul] at b
  have k := dot_le (he i i) (fun t => hm t (mem_univ _))
  rw [show E i i ⬝ᵥ u = -(d i*u i) by linarith,abs_neg,abs_mul,← mul_assoc] at k
  exact (lt_irrefl _ (((le_mul_of_one_le_left pos.le (hd i)).trans k).trans_lt
    (mul_lt_of_lt_one_left pos hs)))

end Saving
end

/-! ## Vanishing of the residual rows -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

lemma smallZero {A B : Ten ι} {J : Finset ι} {u : ι → Vec ι} {x Q c w : ℝ} {v : Vec ι}
    (a : Chart (rows A) J u) (rich : full (sel B J))
    (hx : 0 < x) (hq : 0 < Q) (hc : 0 ≤ c) (hw : 1 ≤ w) (lc : fac ι c < w)
    (budget : (x*Q)^J.card = x^Fintype.card ι)
    (ib : integerRows B) (hb : bound B (c*x))
    (tiny : ∀ f ∈ rows B, ∀ j ∈ J, |f ⬝ᵥ u j| * Q ≤ c)
    (iv : integral v) (sv : ∀ i, |v i| * w ≤ c*x)
    (hv : ∀ j ∈ J, v ⬝ᵥ u j = 0) : v = 0 := by
  by_contra hn
  obtain ⟨M,hM,ne⟩ := rich
  obtain ⟨i,ni⟩ := exchangeRow ne hn
  let Z := M.updateRow i (w • v)
  have pw : 0 < w := by linarith
  have vol := volume a Z (fun _ => c*x) (x*Q) (by intro; positivity) (by positivity)
    (by
      intro j k
      by_cases e : j = i
      · subst j; simpa [Z,abs_mul,abs_of_pos pw,mul_comm] using sv k
      unfold Z; rw [updateRow_ne e]
      obtain ⟨⟨y,z⟩,ez⟩ := sel_sub B J (hM j (mem_univ _))
      rw [← ez]; exact hb _ _ _)
    (by
      intro j k hk
      by_cases e : j = i
      · subst j; simpa [Z,smul_dotProduct,hv k hk] using (show 0 ≤ c*x by positivity)
      unfold Z; rw [updateRow_ne e,mul_comm x Q,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tiny _ (sel_sub _ _ (hM j (mem_univ _))) k hk) hx.le)
  have gap := detGap (M.updateRow i v) (by
    intro j
    by_cases e : j = i
    · simpa [e]
    rw [updateRow_ne e]
    obtain ⟨⟨y,z⟩,ez⟩ := sel_sub B J (hM j (mem_univ _))
    rw [← ez]; exact ib _ _) ni
  unfold Z at vol
  rw [det_updateRow_smul,abs_mul,abs_of_pos pw,budget,prod_const,card_univ,mul_pow,
    ← mul_assoc _ (c^Fintype.card ι)] at vol
  exact lc.not_ge ((le_mul_of_one_le_right pw.le gap).trans (le_of_mul_le_mul_right vol (by positivity)))

lemma symResidual {T A B E : Ten ι} {Q e : ℝ} (a : model T A B E Q)
    (sa : sym A) (st : sym T) (ib : integerRows B) (he : bound E e)
    (large : 2*e < Q) (hq : 0 < Q) : sym (T+E) := by
  intro y z i
  have b := sa y z i
  rw [a,a] at b
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,st y z i] at b
  obtain ⟨k,hk⟩ := ib y z i
  obtain ⟨j,hj⟩ := ib i z y
  rw [hk,hj] at b
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he y z i)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he i z y)
  rcases lt_trichotomy k j with h|h|h
  · have t : (k:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left t hq.le]
  · rw [h] at b; simp only [Pi.add_apply,st y z i]; linarith
  have t : (j:ℝ)+1 ≤ k := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left t hq.le]

lemma impossibleDiagonal {A B N : Ten ι} {p Q : ℝ} {m n : ℕ}
    (sn : sym N) (offZ : ∀ y z, y ≠ z → N y z = 0)
    (ib : integerRows B) (iN : integerRows N) (inv : (diagonalRows N).det ≠ 0)
    (bN : ∀ i, |N i i i| < p*Q)
    (sys : ∀ y z, (p*Q) • B y z + N y z = p • A y z)
    (dy : p*Q = 2^n) (hp : 0 < p) (rk : cap (rows A) m) (hm : m < Fintype.card ι) : False := by
  let z := fun i => N i i i
  have zN : diagonalRows N = Matrix.diagonal z := by
    apply Matrix.ext; intro i j
    by_cases e : j=i
    · simp [diagonalRows,e,z]
    simp [diagonalRows,sn i i j,offZ j i e,Ne.symm e]
  have nz : ∀ i, z i ≠ 0 := by
    rw [zN,det_diagonal,prod_ne_zero_iff] at inv
    exact fun i => inv _ (mem_univ _)
  have ne := parityDet (M:=diagonalRows B) (n:=n) (fun i => ib i i) (fun i => iN i i i)
    nz (by intro i; rw [← dy]; exact bN i)
  rw [← zN,← dy] at ne
  have h := capScaled rk hp.ne' univ _ (by
    intro i _
    exact ⟨(i,i),(sys i i).symm⟩) ne
  rw [card_univ] at h
  exact hm.not_ge h

lemma wholeGap {x : ℝ} (h : whole x) (ne : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨z,rfl⟩ := h
  exact_mod_cast Int.one_le_abs (show z ≠ 0 by exact_mod_cast ne)

lemma symDiag (d : Vec ι) : sym (diag d) := by
  intro i j k
  simp [diag,eps]; split_ifs <;> simp_all
end Saving
end

/-! ## Finite lower bounds in diagonal coordinates -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

lemma exactChart {A : Ten ι} {m l : ℕ} (rk : cap (rows A) m) (dim : Fintype.card ι = m+l) :
    ∃ (J : Finset ι) (u : ι → Vec ι), J.card = l ∧ Chart (rows A) J u := by
  obtain ⟨J,u,h,c⟩ := frame _ (Set.finite_range _) _ rk
  obtain ⟨K,hk,e⟩ := exists_subset_card_eq (show l ≤ J.card by omega)
  exact ⟨K,u,e,chartRestrict c hk⟩

lemma budgetId {Q x : ℝ} {m l : ℕ}
    (dim : Fintype.card ι = m+l) (size : x^m = Q^l) :
    (x*Q)^l = x^Fintype.card ι := by rw [dim,pow_add,mul_pow,size,mul_comm]

/-- Finite precision obstruction. The only variable scale parameters are x, Q, p and e.
Here p is the denominator, not its logarithm. -/
theorem precisionLower {A B E : Ten ι} {d : Vec ι} {Q x e c K p w : ℝ} {m l n : ℕ}
    (dim : Fintype.card ι = m+l) (hm : 1 ≤ m) (hl : 1 ≤ l)
    (size : x^m = Q^l) (hx : 1 ≤ x) (hq : c < Q)
    (hp : 0 < p) (dy : p*Q = 2^n) (ip : integerRows (p • A))
    (sa : sym A) (a : model (diag d) A B E Q) (rk : cap (rows A) m)
    (hd : ∀ i, 1 ≤ |d i|) (he : bound E e) (ep : 0 ≤ e)
    (slow : D ι * (D ι * (D ι * e)) ≤ 1/2) (small : D ι*e < 1) (close : 2*e < Q)
    (ib : integerRows B) (bh : bound B (c*x)) (b : bound (diag d+E) c) (be : e*x ≤ c)
    (hc : 0 ≤ c) (hK : 4 ≤ K) (ck : c ≤ K) (dk : D ι*c ≤ K) (large : fac ι K < x)
    (hw : 1 ≤ w) (lw : overhead ι (K^2) < w) (fw : fac ι K < w) :
    x^2 < p*w := by
  by_contra! thin
  have xp : 0 < x := by linarith
  have qp := hc.trans_lt hq
  have wp : 0 < w := by linarith
  have kp : 0 ≤ K := by linarith
  have k2 : K ≤ K^2 := by nlinarith
  have hb : bound B (K*x) := fun i j k =>
    (bh i j k).trans (mul_le_mul_of_nonneg_right ck xp.le)
  obtain ⟨J,u,hj,chart⟩ := exactChart rk dim
  have budget := budgetId dim size
  rw [← hj] at budget
  have rich := selectFull sa a chart hd he ep slow ib hb b dk hK hx qp budget large
  let N := p • (diag d + E)
  have sys (i j) : (p*Q) • B i j + N i j = p • A i j := by
    rw [a,smul_add,smul_smul,add_comm]; rfl
  have grid : whole (p*Q) := ⟨(2:ℤ)^n,by rw [dy];norm_cast⟩
  have iN : integerRows N := by
    intro i j k
    obtain ⟨z,hz⟩ := ip i j k
    obtain ⟨v,hv⟩ := whole_mul grid (ib i j k)
    have g := congrFun (sys i j) k
    change (p*Q)*B i j k + N i j k = (p • A) i j k at g
    exact ⟨z-v,by rw [Int.cast_sub]; linarith⟩
  have inv := diagInvertible (N:=N) rfl hp hd he small
  have sn : sym N := by
    intro i j k
    simp only [N,Pi.smul_apply,symResidual a sa (symDiag d) ib he close qp i j k]
  have bN (i j k) : |N i j k| ≤ p*c := by
    change |p * (diag d+E) i j k| ≤ _
    rw [abs_mul,abs_of_pos hp]; exact mul_le_mul_of_nonneg_left (b i j k) hp.le
  refine impossibleDiagonal sn ?_ ib iN inv (fun i =>
    (bN i i i).trans_lt (mul_lt_mul_of_pos_left hq hp)) sys dy hp rk (by omega)
  have err (i j) (h : i ≠ j) (k) : |N i j k| ≤ p*e := by
    change |p * (diag d+E) i j k| ≤ _
    rw [abs_mul,abs_of_pos hp]
    apply mul_le_mul_of_nonneg_left _ hp.le
    simpa [diag,h] using (show |E i j k| ≤ e from he i j k)
  have tiny (i j) (h : i ≠ j) (k) : |N i j k| * w ≤ K*x := by
    calc
      _ ≤ p*e*w := mul_le_mul_of_nonneg_right (err i j h k) wp.le
      _ = p*w*e := by ring
      _ ≤ x^2*e := mul_le_mul_of_nonneg_right thin ep
      _ = e*x*x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (be.trans ck) xp.le
  intro y z yz
  by_contra nz
  obtain ⟨k,nk⟩ := Function.ne_iff.mp nz
  have ge := (wholeGap (iN y z k) nk).trans (err y z yz k)
  have gc : x ≤ p*c := by
    calc
      _ ≤ p*e*x := le_mul_of_one_le_left xp.le ge
      _ = p*(e*x) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left be hp.le
  have data : PencilData A B N p Q x (K^2) w m l := by
    refine ⟨hp,qp,xp,by positivity,hw,lw,grid,size,dim,ib,iN,sys,rk,inv,?_,?_⟩
    · intro i j h r
      have mx := mul_le_mul_of_nonneg_right k2 xp.le
      exact ⟨(hb i j r).trans mx,(tiny i j h r).trans mx⟩
    intro i j
    constructor
    · apply (hb i i j).trans
      calc
        _ ≤ K*(p*K) := mul_le_mul_of_nonneg_left
          (gc.trans (mul_le_mul_of_nonneg_left ck hp.le)) kp
        _ = _ := by ring
    exact (bN i i j).trans (by rw [mul_comm p]; exact mul_le_mul_of_nonneg_right (ck.trans k2) hp.le)
  apply nz
  apply smallZero chart rich xp qp kp hw fw budget ib hb
    (fun f hf i hi => (tinyB a chart b qp f hf i hi).trans dk) (iN y z) (tiny y z yz)
  intro i hi
  have zero := offKernel data hm rich hj (chart.ker i hi) _ ⟨y,z,yz,rfl⟩
  have eq := congrArg (fun v => v ⬝ᵥ u i) (sys y z)
  simp only [add_dotProduct,smul_dotProduct,zero,chart.ker i hi _ (rowMem A y z),
    smul_zero,zero_add] at eq
  exact eq

/-- Finite critical error bound after selecting the requisite output rows. -/
theorem errorLower {A B E : Ten ι} {d g : Vec ι} {Q x e c K k w : ℝ} {m l : ℕ}
    (dim : Fintype.card ι = m+l) (hl : 1 ≤ l)
    (size : x^m = Q^l) (hx : 1 ≤ x)
    (sa : sym A) (a : model (diag d) A B E Q) (rk : cap (rows A) m)
    (hd : ∀ i, 1 ≤ |d i|) (he : bound E e) (ep : 0 ≤ e)
    (slow : D ι * (D ι * (D ι * e)) ≤ 1/2)
    (ib : integerRows B) (bh : bound B (c*x)) (b : bound (diag d+E) c)
    (ig : integral g) (gn : ∀ i, g i ≠ 0) (hg : ∀ i, |g i| ≤ c)
    (gd : ∀ i, g i * d i = k) (hk : |k| ≤ c)
    (hc : 0 ≤ c) (hK : 4 ≤ K) (ck : c ≤ K) (dk : D ι*c ≤ K) (large : fac ι K < x)
    (hw : 1 ≤ w) (lw : fac ι (cost ι c) < w) (hq : w ≤ Q) :
    1 < x*e*w := by
  by_contra! thin
  obtain ⟨J,u,hj,chart⟩ := exactChart rk dim
  have budget := budgetId dim size
  rw [← hj] at budget
  have hb : bound B (K*x) := fun i j r =>
    (bh i j r).trans (mul_le_mul_of_nonneg_right ck (by linarith))
  have rich := selectFull sa a chart hd he ep slow ib hb b dk hK hx (by linarith) budget large
  have r := errorVolume a sa chart he bh hg gd hk b hc hx hw hq thin ib ig gn rich budget
  rw [hj] at r
  have g' := pow_le_pow_right₀ hw hl
  rw [pow_one] at g'
  exact lw.not_ge (g'.trans r)
end Saving
end

/-! ## Complex CP rank, closure and stability on the unit sphere -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
abbrev CTen (ι : Type) := ι → ι → ι → ℂ
def liftC (A : Ten ι) : CTen ι := fun y z i => A y z i

/-- At most m complex simple tensors. A finite indexing type permits block products. -/
def CP (A : CTen ι) (m : ℕ) :=
  ∃ (α : Type) (_ : Fintype α), Fintype.card α ≤ m ∧ ∃ f g h : α → ι → ℂ,
    ∀ y z i, A y z i = ∑ j, f j i * g j y * h j z

def border (A : Ten ι) (m : ℕ) := liftC A ∈ closure {T : CTen ι | CP T m}

lemma border_of_cp {A : Ten ι} {m : ℕ} (h : CP (liftC A) m) : border A m := subset_closure h

lemma cpRows {A : CTen ι} {m : ℕ} (h : CP A m)
    {s : Finset ι} {M : Matrix ι ι ℂ} (r : ∀ i ∈ s, ∃ y z, M i = A y z)
    (ne : M.det ≠ 0) : s.card ≤ m := by
  obtain ⟨α,fin,c,f,g,l,a⟩ := h
  have i := (linearIndependent_rows_of_det_ne_zero ne).comp
    (fun j : s => (j:ι)) Subtype.val_injective
  rw [← Fintype.card_coe,← finrank_span_eq_card i]
  refine (Submodule.finrank_mono (t:=Submodule.span ℂ (Set.range f)) ?_).trans
    ((finrank_range_le_card f).trans c)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨y,z,e⟩ := r _ j.property
  change M j.val ∈ Submodule.span ℂ (Set.range f)
  have eq : A y z = ∑ k, (g k y*l k z) • f k := by
    funext b; rw [a,Finset.sum_apply]
    exact sum_congr rfl fun k _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring
  rw [e,eq]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩))

theorem borderCap {A : Ten ι} {m : ℕ} (h : border A m) : cap (rows A) m := by
  intro s M hs ne
  by_contra! bad
  have pick (i) : ∃ y z, i ∈ s → A y z = M i := by
    by_cases hi : i ∈ s
    · obtain ⟨⟨y,z⟩,e⟩ := hs i hi; exact ⟨y,z,fun _ => e⟩
    exact ⟨i,i,by simp [hi]⟩
  choose y z eq using pick
  let V : CTen ι → Matrix ι ι ℂ := fun T => Matrix.of fun i j =>
    if i ∈ s then T (y i) (z i) j else (M i j:ℂ)
  have co : Continuous V := by
    apply continuous_matrix
    intro i j
    by_cases hi : i ∈ s <;> simp only [V,of_apply,hi,ite_true,ite_false] <;> fun_prop
  have sub : {T : CTen ι | CP T m} ⊆ {T | (V T).det = 0} := by
    intro T ht
    change (V T).det = 0
    by_contra hn
    exact bad.not_ge (cpRows ht (s:=s) (by
      intro i hi; exact ⟨y i,z i,by funext j; simp [V,hi]⟩) hn)
  have b : (V (liftC A)).det = 0 :=
    closure_minimal sub (isClosed_eq co.matrix_det continuous_const) h
  have e : V (liftC A) = Complex.ofRealHom.mapMatrix M := by
    apply Matrix.ext; intro i j
    by_cases hi : i ∈ s
    · simp [V,liftC,hi,eq i hi]
    simp [V,hi]
  rw [e,← RingHom.map_det] at b
  exact ne (Complex.ofReal_eq_zero.mp b)

def nonsingular (T : Ten ι) := ∀ w : Vec ι, w ≠ 0 → ∃ z, conv T w z ⬝ᵥ w ≠ 0

lemma uniform {T : Ten ι} (h : nonsingular T) : ∃ δ > 0, strong T δ := by
  let F := fun w : Vec ι => fun z => conv T w z ⬝ᵥ w
  have co : Continuous F := by unfold F conv dotProduct; fun_prop
  let S := Metric.sphere (0 : Vec ι) 1
  have mem (w : Vec ι) (i : ι) (hw : ∀ j, |w j| ≤ 1) (hi : |w i|=1) : w ∈ S := by
    simp only [S,Metric.mem_sphere,dist_zero_right]
    apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simpa using hw))
    simpa [hi] using norm_le_pi_norm w i
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0 : Vec ι) 1).exists_isMinOn hn co.norm.continuousOn
    obtain ⟨z,hz⟩ := h x (by rintro rfl; simp at hx)
    have pos : 0 < ‖F x‖ := norm_pos_iff.mpr (fun a => hz (congrFun a z))
    refine ⟨_,pos,?_⟩
    intro w i hw hi
    by_contra! b
    exact (hm (mem w i hw hi)).not_gt ((pi_norm_lt_iff pos).mpr (by simpa [F] using b))
  exact ⟨1,zero_lt_one, fun w i hw hi => False.elim (hn ⟨w,mem w i hw hi⟩)⟩

lemma stable {T E : Ten ι} {δ e : ℝ} (h : strong T δ) (he : bound E e)
    (small : D ι*(D ι*e) ≤ δ/2) : strong (T+E) (δ/2) := by
  intro w i hw hi
  obtain ⟨z,hz⟩ := h w i hw hi
  have a : conv (T+E) w z = conv T w z + conv E w z := by
    funext j; simp [conv,add_dotProduct]
  have b := dot_le (x:=conv E w z) (C:=D ι*e) (by
    intro k;simpa [conv] using dot_le (he k z) hw) hw
  rw [mul_one] at b
  refine ⟨z,?_⟩
  rw [a,add_dotProduct]
  have v := abs_sub (conv T w z ⬝ᵥ w + conv E w z ⬝ᵥ w) (conv E w z ⬝ᵥ w)
  rw [add_sub_cancel_right] at v
  linarith
end Saving
end

/-! ## Changes of basis on the three axes -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
variable {R : Type} [CommRing R]
abbrev Tensor (ι R : Type) := ι → ι → ι → R

def turn (U : Matrix ι ι R) (A : Tensor ι R) : Tensor ι R :=
  fun y z i => ∑ j, U i j * A j y z
def warp (U : Matrix ι ι R) (A : Tensor ι R) : Tensor ι R :=
  turn U (turn U (turn U A))

lemma turnSum {α : Type} [Fintype α] (U : Matrix ι ι R) (A : Tensor ι R)
    (f g h : α → ι → R) (eq : ∀ y z i, A y z i = ∑ j, f j i*g j y*h j z) (y z i) :
    turn U A y z i = ∑ j, (U *ᵥ g j) i * h j y * f j z := by
  unfold turn
  simp only [eq,Finset.mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro j _
  simp only [mulVec,dotProduct,sum_mul]
  exact sum_congr rfl fun k _ => by ring

lemma warpSum {α : Type} [Fintype α] (U : Matrix ι ι R) (A : Tensor ι R)
    (f g h : α → ι → R) (eq : ∀ y z i, A y z i = ∑ j, f j i*g j y*h j z) (y z i) :
    warp U A y z i = ∑ j, (U *ᵥ f j) i * (U *ᵥ g j) y * (U *ᵥ h j) z :=
  turnSum U _ _ _ _ (turnSum U _ _ _ _ (turnSum U A f g h eq)) y z i

lemma turnBorder {A : Ten ι} {m : ℕ} (rk : border A m) (U : Sq ι) : border (turn U A) m := by
  let V := Complex.ofRealHom.mapMatrix U
  have h : Set.MapsTo (turn V) {T | CP T m} {T | CP T m} := by
    rintro T ⟨α,fin,card,f,g,h,e⟩
    exact ⟨α,fin,card,fun j => V *ᵥ g j,h,f,turnSum V T f g h e⟩
  have eq : liftC (turn U A) = turn V (liftC A) := by
    funext y z i; simp [V,liftC,turn]
  unfold border; rw [eq]
  apply h.closure _ rk
  unfold turn; fun_prop

lemma warpBorder {A : Ten ι} {m : ℕ} (rk : border A m) (U : Sq ι) : border (warp U A) m :=
  turnBorder (turnBorder (turnBorder rk U) U) U

lemma warpSym {A : Ten ι} (sa : sym A) (U : Sq ι) : sym (warp U A) := by
  intro y z i
  simp only [warp,turn,mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro k _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro b _
  rw [sa]; ring

lemma turnAdd (U : Sq ι) (A B : Ten ι) : turn U (A+B) = turn U A + turn U B := by
  funext y z i; simp [turn,mul_add,sum_add_distrib]
lemma turnSmul (U : Sq ι) (A : Ten ι) (p : ℝ) : turn U (p • A) = p • turn U A := by
  funext y z i; simp [turn,mul_sum,mul_left_comm]
lemma warpModel {T A B E : Ten ι} {Q : ℝ} (a : model T A B E Q) (U : Sq ι) :
    model (warp U T) (warp U A) (warp U B) (warp U E) Q := by
  have eq : A = (T+E)+Q • B := funext fun y => funext fun z => a y z
  intro y z
  simp only [eq,warp,turnAdd,turnSmul,Pi.add_apply,Pi.smul_apply]

lemma turnInt {A : Ten ι} {U : Sq ι} (iu : ∀ i, integral (U i))
    (ia : integerRows A) : integerRows (turn U A) :=
  fun y z i => whole_sum _ _ fun j _ => whole_mul (iu i j) (ia j y z)
lemma warpGrid {A : Ten ι} {U : Sq ι} {p : ℝ} (iu : ∀ i, integral (U i))
    (ia : integerRows (p • A)) : integerRows (p • warp U A) := by
  unfold warp; rw [← turnSmul,← turnSmul,← turnSmul]
  exact turnInt iu (turnInt iu (turnInt iu ia))
lemma turnBound {A : Ten ι} {U : Sq ι} {c e : ℝ}
    (hu : ∀ i j, |U i j| ≤ c) (h : bound A e) : bound (turn U A) (D ι*(c*e)) :=
  fun y z i => dot_le (hu i) (y:=fun j => A j y z) (fun j => h j y z)
lemma warpBound {A : Ten ι} {U : Sq ι} {c e : ℝ}
    (hu : ∀ i j, |U i j| ≤ c) (h : bound A e) : bound (warp U A) ((D ι*c)^3*e) := by
  rw [show (D ι*c)^3*e = D ι*(c*(D ι*(c*(D ι*(c*e))))) by ring]
  exact turnBound hu (turnBound hu (turnBound hu h))

theorem warpDiag {T : Ten ι} {v : ι → Vec ι} {d : Vec ι} {U : Sq ι} {b : ℝ}
    (tv : ∀ y z i, T y z i = ∑ j, d j * v j i * v j y * v j z)
    (dual : ∀ j, U *ᵥ v j = b • eps j) :
    warp U T = diag (fun i => b^3*d i) := by
  funext y z i
  rw [warpSum U T (fun j => d j • v j) v v tv]
  simp only [mulVec_smul,dual,Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem z (mem_univ _)]
  · by_cases hy : y=z <;> by_cases hi : i=z <;> simp [diag,eps,hy,hi]; ring
  intro j _ hj; simp [eps,Pi.single_apply,Ne.symm hj]
end Saving
end

/-! ## Clearing denominators and excluding smaller ranks -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

def rationalDiag (T : Ten ι) :=
  ∃ (v : Matrix ι ι ℚ) (d : ι → ℚ), v.det ≠ 0 ∧ (∀ j, d j ≠ 0) ∧
    ∀ y z i, T y z i = ∑ j, (d j:ℝ) * v j i * v j y * v j z

lemma clearRat {α : Type} [Fintype α] (v : α → ℚ) :
    ∃ b : ℕ, 0 < b ∧ ∀ i, ∃ z : ℤ, (b:ℚ)*v i = z := by
  classical
  let b := ∏ i, (v i).den
  refine ⟨b,prod_pos (fun _ _ => Rat.den_pos _),?_⟩
  intro i
  obtain ⟨a,e⟩ := (dvd_prod_of_mem (fun j => (v j).den) (mem_univ i))
  refine ⟨(a:ℤ)*(v i).num,?_⟩
  have hb : (b:ℚ) = (v i).den * (a:ℚ) := by exact_mod_cast e
  rw [hb]; nth_rw 2 [show v i = ((v i).num : ℚ) / (v i).den by
    simpa only [Rat.cast_id] using (Rat.cast_def (K:=ℚ) (v i))]
  push_cast
  have hn : ((v i).den:ℚ) ≠ 0 := by exact_mod_cast (v i).den_pos.ne'
  field_simp

theorem integerChart {T : Ten ι} (h : rationalDiag T) :
    ∃ (U : Sq ι) (d : Vec ι), (∀ i, integral (U i)) ∧ integral d ∧
      (∀ i, 1 ≤ |d i|) ∧ warp U T = diag d := by
  obtain ⟨v,q,hv,hq,tv⟩ := h
  let W := vᵀ⁻¹
  obtain ⟨a,ha,ia⟩ := clearRat (fun p : ι × ι => W p.1 p.2)
  obtain ⟨b,hb,ib⟩ := clearRat q
  let c := (a:ℝ)*b
  let U : Sq ι := Matrix.of fun i j => c * W i j
  let d := fun i => c^3*(q i:ℝ)
  have iu (i) : integral (U i) := by
    intro j
    obtain ⟨z,hz⟩ := ia (i,j)
    have e : (a:ℝ)* W i j = z := by exact_mod_cast hz
    exact ⟨(b:ℤ)*z,by simp [U,c,← e]; ring⟩
  have id' : integral d := by
    intro i
    obtain ⟨z,hz⟩ := ib i
    have e : (b:ℝ)* (q i:ℝ) = z := by exact_mod_cast hz
    exact ⟨(a:ℤ)^3*b^2*z, by simp [d,c,← e]; ring⟩
  refine ⟨U,d,iu,id',fun i => wholeGap (id' i) (by
    have hn : (q i:ℝ) ≠ 0 := by exact_mod_cast hq i
    unfold d c; positivity),?_⟩
  apply warpDiag (v:=fun j i => (v j i:ℝ)) (d:=fun i => (q i:ℝ)) (b:=c) tv
  intro j
  have e := nonsing_inv_mul vᵀ (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hv)
  funext i
  have b' : ∑ k, W i k * v j k = (1 : Matrix ι ι ℚ) i j := congrArg (fun M => M i j) e
  have g := congrArg (fun z : ℚ => (z:ℝ)) b'
  push_cast at g
  simp only [mulVec,dotProduct,U,of_apply,mul_assoc,← mul_sum,g,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i=j <;> simp [eps,Matrix.one_apply,hi]

lemma reciprocal {d : Vec ι} (id' : integral d) (hd : ∀ i, 1 ≤ |d i|) :
    ∃ (g : Vec ι) (k : ℝ), integral g ∧ (∀ i, g i ≠ 0) ∧ ∀ i, g i*d i = k := by
  choose v hv using id'
  let g := fun i => ∏ j ∈ univ.erase i, d j
  have n (i) : d i ≠ 0 := abs_pos.mp (by linarith [hd i])
  refine ⟨g,∏ j, d j,?_,fun i => prod_ne_zero_iff.mpr (fun j _ => n j),
    fun i => prod_erase_mul _ _ (mem_univ i)⟩
  exact fun i => ⟨∏ j ∈ univ.erase i, v j,by simp [g,hv]⟩

lemma diagStrong {d : Vec ι} (hd : ∀ i, 1 ≤ |d i|) : strong (diag d) 1 := by
  intro w i _ hi
  refine ⟨i,?_⟩
  have e : conv (diag d) w i = (d i*w i) • eps i := by
    funext j
    by_cases h : j = i <;> simp [conv,diag,h,eps,smul_dotProduct]
  rw [e,smul_dotProduct,smul_eq_mul,eps_dot,abs_mul,abs_mul,hi,mul_one,mul_one]
  exact hd i

/-- The same constant works for every admissible precision and rank. -/
theorem heightLower {T : Ten ι} (h : nonsingular T) (c : ℝ) (hc : 0 ≤ c) :
    ∃ δ > 0, ∃ K : ℝ, ∀ {A B E : Ten ι} {Q H e : ℝ} {m l : ℕ},
    Fintype.card ι = m+l → border A m → sym A → model T A B E Q →
    bound (T+E) c → bound E e → D ι*(D ι*e) ≤ δ →
    integerRows B → bound B H → 1 ≤ H → 1 ≤ Q → Q^l ≤ K * H^m := by
  obtain ⟨d,hd,st⟩ := uniform h
  refine ⟨d/2,by positivity,fac ι (1+D ι*c+D ι*c/(d/2)),?_⟩
  intro A B E Q H e m l dim rk sa a b he small ib bh hh hq
  exact volumeHeight (borderCap rk) sa a b (stable st he small) (by positivity) hc ib bh hh hq l dim

theorem rankTight {T A B E : Ten ι} {Q H δ C x c : ℝ} {m l : ℕ}
    (dim : Fintype.card ι = m+l) (hm : 1 ≤ m) (size : x^m = Q^l)
    (sa : sym A) (a : model T A B E Q) (b : bound (T+E) C)
    (s : strong (T+E) δ) (hd : 0 < δ) (hc : 0 ≤ C)
    (ib : integerRows B) (bh : bound B H) (hh : 1 ≤ H) (hq : 1 ≤ Q)
    (hx : 0 < x) (ch : H ≤ c*x)
    (large : fac ι (1+D ι*C+D ι*C/δ) * c^(m-1) < x*Q) :
    ¬ border A (m-1) := by
  intro rk
  have h := volumeHeight (borderCap rk) sa a b s hd hc ib bh hh hq (l+1) (by omega)
  have kp : 0 ≤ fac ι (1+D ι*C+D ι*C/δ) := by unfold fac D; positivity
  have p := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ch _) kp)
  rw [pow_succ,← size,mul_pow c,← mul_assoc] at p
  have g := p.trans_lt (mul_lt_mul_of_pos_right large (pow_pos hx _))
  rw [show x*Q*x^(m-1) = x^m*Q by
    rw [mul_right_comm,← pow_succ',Nat.sub_add_cancel hm]] at g
  exact lt_irrefl _ g
end Saving
end

/-! ## Simultaneous lower bounds in the original coordinates -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
lemma boundUp {A : Ten ι} {c d : ℝ} (h : bound A c) (l : c ≤ d) : bound A d :=
  fun _ _ _ => (h _ _ _).trans l
lemma boundAdd {A B : Ten ι} {c d : ℝ} (a : bound A c) (b : bound B d) :
    bound (A+B) (c+d) := fun i j k => (abs_add_le _ _).trans (add_le_add (a i j k) (b i j k))
lemma bounded {α : Type} [Finite α] (v : α → ℝ) : ∃ c, 1 ≤ c ∧ ∀ i, |v i| ≤ c := by
  obtain ⟨c,h⟩ := (Set.finite_range (fun i => |v i|)).bddAbove
  exact ⟨max 1 c,le_max_left _ _,fun i => (h ⟨i,rfl⟩).trans (le_max_right _ _)⟩

lemma eventualSmall {x e a b : ℝ} (h : e*x ≤ b) (hx : 0 < x) (ha : 0 ≤ a)
    (large : 2*a*b < x) : a*e < 1/2 := by
  apply lt_of_mul_lt_mul_right _ hx.le
  linarith [mul_le_mul_of_nonneg_left h ha]

set_option maxHeartbeats 2000000 in
/-- The three simultaneous lower bounds and rank rigidity for every rationally
diagonalizable target, in its original coordinates. For m=r*l one takes x^r=Q.
L and W are independent of Q, the grid, the approximation, and its correction. -/
theorem rationalLower {T : Ten ι} (t : rationalDiag T) {m l : ℕ}
    (dim : Fintype.card ι = m+l) (hm : 1 ≤ m) (hl : 1 ≤ l)
    (M : ℝ) (hM : 1 ≤ M) :
    ∃ L W : ℝ, 1 ≤ L ∧ 1 ≤ W ∧
    ∀ {A B E : Ten ι} {Q H e x : ℝ},
      L < x → x ≤ Q → x^m = Q^l → border A m → sym A → model T A B E Q →
      integerRows B → bound B H → 1 ≤ H → H ≤ M*x → bound E e → 0 ≤ e → e*x ≤ M →
      Q^l ≤ W * H^m ∧ ¬ border A (m-1) ∧ 1 < x*e*W ∧
      ∀ (p : ℝ) (n : ℕ), 0 < p → p*Q = 2^n → integerRows (p • A) → x^2 < p*W := by
  obtain ⟨U,d,iu,id',hd,wd⟩ := integerChart t
  obtain ⟨g,k,ig,gn,gd⟩ := reciprocal id' hd
  obtain ⟨a,ha,ua⟩ := bounded (fun j : ι × ι => U j.1 j.2)
  obtain ⟨b,hb,tb⟩ := bounded (fun j : ι × ι × ι => diag d j.1 j.2.1 j.2.2)
  obtain ⟨f,hf,gf⟩ := bounded g
  have dp : 1 ≤ D ι := by unfold D; exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  let R := (D ι*a)^3
  have hr : 1 ≤ R := one_le_pow₀ (one_le_mul_of_one_le_of_one_le dp ha)
  have dr : 0 ≤ D ι := by linarith
  have rp : 0 ≤ R := by linarith
  have mp : 0 ≤ M := by linarith
  let c := max (max (b+1) (R*M)) (max f |k|)
  have cb : b+1 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have cr : R*M ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have cg : f ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have ck : |k| ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  have cp : 0 ≤ c := by linarith
  let K := 4+c+D ι*c
  have dk : D ι*c ≤ K := le_add_of_nonneg_left (by positivity)
  have kc : 4+c ≤ K := le_add_of_nonneg_right (by positivity)
  let h := fac ι (1+D ι*c+D ι*c/(1/2))
  let w := 1+max (max (fac ι K) (overhead ι (K^2))) (max (fac ι (cost ι c)) (max 1 (h*R^m)))
  have wm : max (max (fac ι K) (overhead ι (K^2))) (max (fac ι (cost ι c)) (max 1 (h*R^m))) < w :=
    lt_add_of_pos_left _ zero_lt_one
  simp only [max_lt_iff] at wm
  obtain ⟨⟨wf,wo⟩,we,w1,wh⟩ := wm
  have wr := le_mul_of_one_le_left (by linarith : 0 ≤ w) hr
  let L := max (R*w) (max c (max (fac ι K) (max (h*c^(m-1)) (2*(D ι*D ι*D ι)*c))))
  have lw : R*w ≤ L := le_max_left _ _
  refine ⟨L,R*w,by linarith,by linarith,?_⟩
  intro A B E Q H e x lx xq size rk sa modelA ib bh hh budget he ep close
  have facts := lx
  unfold L at facts
  simp only [max_lt_iff] at facts
  obtain ⟨_,cx,kx,bx,sx⟩ := facts
  have hx : 1 ≤ x := by linarith
  have xp : 0 < x := by linarith
  have u' (i j) : |U i j| ≤ a := ua (i,j)
  have be : R*e*x ≤ c := by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left close rp).trans cr
  have sm : D ι * (D ι * (D ι * (R*e))) < 1/2 := by
    rw [← mul_assoc,← mul_assoc]
    exact eventualSmall be xp (by positivity) sx
  have z3 := (le_mul_of_one_le_left (by positivity : 0 ≤ D ι*(D ι*(R*e))) dp).trans_lt sm
  have z2 := (le_mul_of_one_le_left (by positivity : 0 ≤ D ι*(R*e)) dp).trans_lt z3
  have z1 := (le_mul_of_one_le_left (by positivity : 0 ≤ R*e) dp).trans_lt z2
  have ew := warpBound u' he
  have b' : bound (diag d + warp U E) c :=
    boundUp (boundAdd (show bound (diag d) b from fun y z i => tb (y,z,i)) ew)
      (show b+R*e ≤ c by linarith)
  have st := stable (diagStrong hd) ew z3.le
  have a' := warpModel modelA U
  rw [wd] at a'
  have s' := warpSym sa U
  have r' := warpBorder rk U
  have i' := turnInt iu (turnInt iu (turnInt iu ib))
  have h' : bound (warp U B) (R*H) := warpBound u' bh
  have h0 := one_le_mul_of_one_le_of_one_le hr hh
  have h1 : R*H ≤ c*x := by
    calc
      _ ≤ R*(M*x) := mul_le_mul_of_nonneg_left budget rp
      _ = R*M*x := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right cr xp.le
  have h2 := boundUp h' h1
  have z := volumeHeight (borderCap r') s' a' b' st (by norm_num) cp i' h' h0 (hx.trans xq) l dim
  rw [mul_pow,← mul_assoc] at z
  refine ⟨z.trans (mul_le_mul_of_nonneg_right (wh.le.trans wr) (pow_nonneg (by linarith) _)),
    fun bad => rankTight dim hm size s' a' b' st (by norm_num) cp i' h' h0 (hx.trans xq)
      xp h1 (bx.trans_le (le_mul_of_one_le_right xp.le (hx.trans xq))) (warpBorder bad U),?_,?_⟩
  · have ht := errorLower dim hl size hx s' a' (borderCap r') hd ew (mul_nonneg rp ep)
      sm.le i' h2 b' ig gn (fun i => (gf i).trans cg) gd ck cp (by linarith : 4 ≤ K)
      (by linarith) dk kx w1.le we (by linarith)
    exact ht.trans_eq (by ring)
  intro p n hp dy ip
  have pt := precisionLower dim hm hl size hx (cx.trans_le xq) hp dy (warpGrid iu ip) s' a'
    (borderCap r') hd ew (mul_nonneg rp ep) sm.le (by linarith) (by linarith)
    i' h2 b' be cp (by linarith : 4 ≤ K) (by linarith) dk kx w1.le wo wf
  exact pt.trans_le (mul_le_mul_of_nonneg_left wr hp.le)
end Saving
end

#print axioms Saving.volumeHeight
#print axioms Saving.borderCap
#print axioms Saving.heightLower
#print axioms Saving.rankTight
#print axioms Saving.integerChart
#print axioms Saving.errorLower
#print axioms Saving.precisionLower
#print axioms Saving.rationalLower
