import RankSavingBounds
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination

/-!
# Rank saving, matching constructions (Lean and Mathlib v4.37.1)

Main results: `theoremA` and `theoremB`. In this file r = n + 1,
the number of blocks is l, and m = l * r. See `attainable`,
`heightLaw` and `precisionLaw` for the quantifiers behind the rates.
A block uses rational nodes or the full set of complex roots of unity.
-/

/-! ## Interpolation over complex scalars -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
variable {n : ℕ} {β : Type} [Fintype β]

def geom (b t : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => b^(k+1)+t*geom b t k

lemma telescope (b t : ℂ) (k : ℕ) : (t-b)*geom b t k = t^(k+1)-b^(k+1) := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom,mul_add,← mul_assoc,mul_comm (t-b) t,mul_assoc t,ih,pow_succ t (k+1),pow_succ b (k+1)]
    ring

structure Block (ι : Type) (n : ℕ) where
  j : ι → ℂ
  f : Fin (n+1) → ι → ℂ
  a : Fin (n+1) → ℂ
  d : ℂ
  b : Fin (n+1) → ℂ
  w : Fin (n+1) → ℂ
  moments : ∀ k ≤ n, ∑ i, w i * b i^k = if k = n then d else 0

def cubeC (f : ι → ℂ) : CTen ι := fun y z i => f i*f y*f z

namespace Block
variable (B : Block ι n)
def target : CTen ι := fun y z i => B.d*cubeC B.j y z i + ∑ k, B.a k*cubeC (B.f k) y z i

def input (t : ℂ) (k : Fin (n+1)) (i : ι) := (t-B.b k)*B.f k i+B.j i
def output (t : ℂ) (k : Fin (n+1)) (i : ι) :=
  B.a k * B.f k i + B.w k * geom (B.b k) t (n+2) * B.j i

def l0 (k : Fin (n+1)) (y z i : ι) :=
  (B.j i-B.b k*B.f k i)*(B.j y-B.b k*B.f k y)*
    (B.a k * B.f k z+B.w k*B.b k^(n+2)*B.j z)
def l1 (k : Fin (n+1)) (y z i : ι) :=
  (B.j i*B.f k y+B.f k i*B.j y-2*B.b k*B.f k i*B.f k y)* (B.a k*B.f k z) +
  B.w k*B.j z*(B.j i*B.j y*B.b k^(n+1)-B.f k i*B.f k y*B.b k^(n+3))
def h0 (k : Fin (n+1)) (y z i : ι) :=
  B.w k*B.j z*(B.j i*B.f k y+B.f k i*B.j y-B.b k*B.f k i*B.f k y)
def h1 (k : Fin (n+1)) (y z i : ι) := B.w k*B.j z*(B.f k i*B.f k y)

lemma geomSum (t : ℂ) : ∑ k, B.w k * geom (B.b k) t n = B.d := by
  have h (m : ℕ) (hm : m ≤ n) : ∑ k, B.w k * geom (B.b k) t m =
      if m=n then B.d else 0 := by
    induction m with
    | zero => simpa [geom] using B.moments 0 hm
    | succ m ih =>
      simp only [geom,mul_add,mul_left_comm (B.w _) t,sum_add_distrib,← mul_sum,
        ih (by omega),B.moments _ hm,show m ≠ n by omega,ite_false,mul_zero,add_zero]
  simpa using h n le_rfl

set_option maxHeartbeats 1000000 in
lemma expand (t : ℂ) (k : Fin (n+1)) (y z i : ι) :
    B.input t k i * B.input t k y * B.output t k z =
    B.l0 k y z i + t*B.l1 k y z i + t^2*(B.a k*cubeC (B.f k) y z i) +
      t^(n+3)*(B.h0 k y z i + t*B.h1 k y z i) +
      (t^2*cubeC B.j y z i)*(B.w k*geom (B.b k) t n) := by
  unfold input output l0 l1 h0 h1 cubeC
  have v := telescope (B.b k) t (n+2)
  have d : geom (B.b k) t (n+2) =
    B.b k^(n+2)+t*(B.b k^(n+1)+t*geom (B.b k) t n) := by rfl
  rw [d] at v ⊢
  linear_combination B.w k*B.j z*((t-B.b k)*B.f k i*B.f k y+B.j i*B.f k y+B.f k i*B.j y) * v

lemma combine (t : ℂ) (y z i : ι) :
    ∑ k, B.input t k i * B.input t k y * B.output t k z =
    (∑ k, B.l0 k y z i) + t*(∑ k, B.l1 k y z i) + t^2*B.target y z i +
      t^(n+3)*((∑ k, B.h0 k y z i) + t*(∑ k, B.h1 k y z i)) := by
  simp only [expand,sum_add_distrib,← mul_sum,geomSum,target]
  ring
end Block

def together (V : β → Block ι n) (F : Block ι n → Fin (n+1) → CTen ι) : CTen ι :=
  fun y z i => ∑ b, ∑ k, F (V b) k y z i

def matchesTarget (V : β → Block ι n) (T : Ten ι) :=
  ∀ y z i, (T y z i:ℂ) = ∑ b, (V b).target y z i

lemma productSum (V : β → Block ι n) {T : Ten ι} (e : matchesTarget V T) (t : ℂ) (y z i : ι) :
    ∑ p : β × Fin (n+1), (V p.1).input t p.2 i * (V p.1).input t p.2 y *
      (V p.1).output t p.2 z =
    together V Block.l0 y z i + t*together V Block.l1 y z i + t^2*T y z i +
      t^(n+3)*(together V Block.h0 y z i + t*together V Block.h1 y z i) := by
  rw [Fintype.sum_prod_type,e]
  simp only [Block.combine,sum_add_distrib,← mul_sum,together]

end Saving
end

/-! ## Sums of coefficients and their denominators -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
variable {n : ℕ} {β : Type} [Fintype β]

inductive Term | l0 | l1 | h0 | h1
  deriving Fintype, DecidableEq

def piece : Term → Block ι n → Fin (n+1) → CTen ι
  | .l0 => Block.l0
  | .l1 => Block.l1
  | .h0 => Block.h0
  | .h1 => Block.h1

def coeffSet (V : β → Block ι n) (t : Term) := together V (piece t)
def cleared (V : β → Block ι n) (M : ℕ) :=
  ∀ t y z i, ∃ k : ℤ, (M:ℂ)*coeffSet V t y z i = k

/-- A common device for rational interpolation and the integral cyclic construction.
P records which functions of the node have an admissible sum. -/
structure Admits (B : Block ι n) (P : (Fin (n+1) → ℂ) → Prop) : Prop where
  add : ∀ {u v}, P u → P v → P (fun k => u k + v k)
  sub : ∀ {u v}, P u → P v → P (fun k => u k - v k)
  a : P B.a
  w : P B.w
  b : ∀ {u}, P u → P (fun k => u k * B.b k)
  j : ∀ i, ∀ {u}, P u → P (fun k => u k * B.j i)
  f : ∀ i, ∀ {u}, P u → P (fun k => u k * B.f k i)

set_option maxHeartbeats 600000 in
lemma allAdmit {B : Block ι n} {P : (Fin (n+1) → ℂ) → Prop}
    (h : Admits B P) (t : Term) (y z i : ι) : P (fun k => piece t B k y z i) := by
  have pw {u} (hu : P u) (d : ℕ) : P (fun k => u k * B.b k^d) := by
    induction d with
    | zero => simpa
    | succ d ih => simpa only [pow_succ,← mul_assoc] using h.b ih
  have one (x) {u} (hu : P u) : P (fun k => u k * (B.j x - B.b k * B.f k x)) := by
    simp only [mul_sub,← mul_assoc]
    exact h.sub (h.j x hu) (h.f x (h.b hu))
  have two {u} (hu : P u) := h.add (h.f y (h.j i hu)) (h.j y (h.f i hu))
  have three {u} (hu : P u) := h.f y (h.f i (h.b hu))
  cases t with
  | l0 =>
    convert one y (one i (h.add (h.f z h.a) (h.j z (pw h.w (n+2))))) using 1
    funext k; simp only [piece,Block.l0]; ring
  | l1 =>
    have x := h.f z h.a
    have v := h.j z h.w
    convert h.add (h.sub (two x) (h.add (three x) (three x)))
      (h.sub (pw (h.j y (h.j i v)) (n+1)) (pw (h.f y (h.f i v)) (n+3))) using 1
    funext k; simp only [piece,Block.l1]; ring
  | h0 =>
    convert h.sub (two (h.j z h.w)) (three (h.j z h.w)) using 1
    funext k; simp only [piece,Block.h0]; ring
  | h1 =>
    convert h.f y (h.f i (h.j z h.w)) using 1
    funext k; simp only [piece,Block.h1]; ring

def ratC (x : ℂ) := ∃ z : ℚ, x = z
def ratSeq (v : Fin (n+1) → ℂ) := ∀ i, ratC (v i)
lemma ratMul {a b : ℂ} (x : ratC a) (y : ratC b) : ratC (a*b) := by
  obtain ⟨u,rfl⟩ := x; obtain ⟨v,rfl⟩ := y; exact ⟨u*v,by simp⟩

lemma ratAdmit {B : Block ι n} (ha : ratSeq B.a) (hw : ratSeq B.w)
    (hb : ratSeq B.b) (hj : ∀ i, ratC (B.j i)) (hf : ∀ i, ratSeq (fun k => B.f k i)) :
    Admits B ratSeq := by
  refine ⟨?_,?_,ha,hw,fun hu k => ratMul (hu k) (hb k),
    fun i _ hu k => ratMul (hu k) (hj i),fun i _ hu k => ratMul (hu k) (hf i k)⟩
  · intro u v a b k; obtain ⟨x,hx⟩ := a k; obtain ⟨y,hy⟩ := b k
    exact ⟨x+y,by simp [hx,hy]⟩
  intro u v a b k; obtain ⟨x,hx⟩ := a k; obtain ⟨y,hy⟩ := b k
  exact ⟨x-y,by simp [hx,hy]⟩

lemma commonDen {V : β → Block ι n} (h : ∀ b, Admits (V b) ratSeq) :
    ∃ M : ℕ, 0 < M ∧ cleared V M := by
  have a (p : Term × ι × ι × ι) : ratC (coeffSet V p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have e (b : β) (k : Fin (n+1)) := allAdmit (h b) p.1 p.2.1 p.2.2.1 p.2.2.2 k
    unfold ratC at e
    choose q hq using e
    exact ⟨∑ b, ∑ k, q b k,by simp [coeffSet,together,hq]⟩
  unfold ratC at a
  choose q hq using a
  obtain ⟨M,hm,hM⟩ := clearRat q
  refine ⟨M,hm,?_⟩
  intro t i j k
  obtain ⟨z,hz⟩ := hM (t,i,j,k)
  have e : coeffSet V t i j k = _ := hq (t,i,j,k)
  rw [e]
  exact ⟨z,by exact_mod_cast hz⟩

def nodes (n : ℕ) (i : Fin (n+1)) : ℚ := i.val
lemma rationalWeights (n : ℕ) (d : ℚ) :
    ∃ w : Fin (n+1) → ℚ, ∀ k ≤ n,
      ∑ i, (w i:ℂ)*(nodes n i:ℂ)^k = if k = n then (d:ℂ) else 0 := by
  let A := vandermonde (nodes n)
  have h : A.det ≠ 0 := det_vandermonde_ne_zero_iff.mpr (by
    intro i j e; apply Fin.ext; unfold nodes at e; exact_mod_cast e)
  let v := fun i : Fin (n+1) => if i.val=n then d else 0
  let w := v ᵥ* A⁻¹
  have e : w ᵥ* A = v := by
    unfold w; rw [vecMul_vecMul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),vecMul_one]
  refine ⟨w,?_⟩
  intro k hk
  have b : ∑ i, w i*(nodes n i)^k = if k=n then d else 0 := congrFun e ⟨k,by omega⟩
  by_cases eq : k=n <;> simpa [eq] using congrArg (fun z : ℚ => (z:ℂ)) b

end Saving
end

/-! ## Rational blocks and grid rounding -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
variable {n l : ℕ} {β : Type} [Fintype β]
lemma rationalBlocks {T : Ten ι} (t : rationalDiag T)
    (dim : Fintype.card ι = l * (n+2)) :
    ∃ (V : Fin l → Block ι n) (M : ℕ), matchesTarget V T ∧ 0 < M ∧ cleared V M := by
  obtain ⟨v,d,_,_,tv⟩ := t
  let e : (Fin l × Option (Fin (n+1))) ≃ ι :=
    Fintype.equivOfCardEq (by simp [dim])
  choose w hw using (fun j => rationalWeights n (d (e (j,none))))
  let V : Fin l → Block ι n := fun j =>
    ⟨fun i => (v (e (j,none)) i:ℂ),fun k i => (v (e (j,some k)) i:ℂ),
      fun k => d (e (j,some k)),d (e (j,none)),fun k => nodes n k,fun k => w j k,hw j⟩
  have ok (j) : Admits (V j) ratSeq := ratAdmit
    (fun i => ⟨_,rfl⟩) (fun i => ⟨_,rfl⟩) (fun i => ⟨_,rfl⟩)
    (fun i => ⟨_,rfl⟩) (fun i k => ⟨_,rfl⟩)
  obtain ⟨M,hm,hM⟩ := commonDen ok
  refine ⟨V,M,?_,hm,hM⟩
  intro y z i
  rw [tv,← e.sum_comp,Fintype.sum_prod_type]
  simp only [Fintype.sum_option,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ratCast]
  apply sum_congr rfl; intro j _
  simp only [V,Block.target,cubeC,mul_assoc]

def stepGrid (n q : ℕ) := (q+n)/(n+1)
def scaleGrid (n : ℕ) : ℕ := if n=1 then 2 else 1

theorem gridBounds (hn : 1 ≤ n) {q : ℕ} (hq : 6 ≤ q) :
    let k := stepGrid n q
    q ≤ k*(n+1) ∧ k*(n+1) ≤ q+n ∧ (2^(2*k):ℕ) ∣ 2^q*scaleGrid n := by
  let k := stepGrid n q
  have a : k*(n+1) ≤ q+n := by
    rw [mul_comm]; exact Nat.mul_div_le _ _
  have b : q ≤ k*(n+1) := by
    have r := Nat.div_add_mod (q+n) (n+1)
    have u := Nat.mod_lt (y:=n+1) (q+n) (Nat.succ_pos n)
    rw [mul_comm]; unfold k stepGrid; omega
  refine ⟨b,a,?_⟩
  change 2^(2*k) ∣ 2^q*scaleGrid n
  by_cases e : n=1
  · rw [scaleGrid,ite_eq_left e,← pow_succ]
    apply Nat.pow_dvd_pow; subst n; omega
  rw [scaleGrid,ite_eq_right e,mul_one]
  apply Nat.pow_dvd_pow
  have kp : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro eq; simp [eq] at b;omega)
  have t := Nat.mul_le_mul (show 3 ≤ n+1 by omega) (show k-1 ≤ k-1 by omega)
  rw [Nat.mul_sub (n+1), Nat.mul_one,mul_comm (n+1)] at t
  omega

def value (n q : ℕ) : ℝ := 2^(stepGrid n q)

lemma gridReal (hn : 1 ≤ n) {q : ℕ} (hq : 6 ≤ q) :
    1 ≤ value n q ∧ 2^q ≤ (value n q)^(n+1) ∧
    (value n q)^(n+1) ≤ (2:ℝ)^q*2^n ∧
    ∃ u v : ℕ, (value n q)^(n+1) = 2^q*(u:ℝ) ∧
      2^q*(scaleGrid n:ℝ) = (value n q)^2*(v:ℝ) := by
  obtain ⟨a,b,d⟩ := gridBounds hn hq
  obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 a
  obtain ⟨v,hv⟩ := d
  unfold value
  rw [← pow_mul,← pow_add,← pow_mul,mul_comm (stepGrid n q) 2]
  exact ⟨one_le_pow₀ (by norm_num),pow_le_pow_right₀ (by norm_num) a,
    pow_le_pow_right₀ (by norm_num) b,u,v,by exact_mod_cast hu,by exact_mod_cast hv⟩

def upperAt (T : Ten ι) (m n q : ℕ) (K : ℝ) : Prop :=
  ∃ A B E : Ten ι, CP (liftC A) m ∧ sym A ∧ model T A B E (2^q) ∧ integerRows B ∧
    integerRows ((2:ℝ)^q • A) ∧ integerRows ((value n q)^2 • A) ∧
    bound B (K*value n q) ∧ bound E (K/value n q)

lemma gridInt {A B E T : Ten ι} {Q s : ℝ} (it : integerRows T) (ib : integerRows B)
    (a : model T A B E Q) (is' : whole s) (iq : whole Q) (ie : integerRows (s • E)) :
    integerRows (s • A) := by
  intro i j k
  have h := congrFun (a i j) k
  change whole (s * A i j k)
  simp only [h,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add]
  exact whole_add (whole_add (whole_mul is' (it i j k)) (ie i j k))
    (whole_mul is' (whole_mul iq (ib i j k)))

lemma realize {V : β → Block ι n} {M : ℕ} (h : cleared V M) :
    ∃ (F : Term → Ten ι) (c : ℝ), 1 ≤ c ∧ (∀ t, bound (F t) c) ∧ (∀ t, integerRows (F t)) ∧
    ∀ t y z i, (F t y z i:ℂ) = (M:ℂ)*coeffSet V t y z i := by
  unfold cleared at h
  choose f hf using h
  obtain ⟨c,hc,b⟩ := bounded (fun p : Term × ι × ι × ι => (f p.1 p.2.1 p.2.2.1 p.2.2.2 : ℝ))
  exact ⟨fun t y z i => f t y z i,c,hc,fun t y z i => b (t,y,z,i),
    fun t y z i => ⟨_,rfl⟩,by intros; simp [hf]⟩
end Saving
end

/-! ## CP construction at every sufficiently fine grid -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
variable {n l : ℕ} {β : Type} [Fintype β]
lemma sumGrid {s t : ℝ} {L H : Ten ι} (hs : whole s) (ht : whole t)
    (il : integerRows L) (ih : integerRows H) : integerRows (s • (L + t • H)) :=
  fun i j k => whole_mul hs (whole_add (il i j k) (whole_mul ht (ih i j k)))

lemma sumBound {s t c : ℝ} {L H : Ten ι} (hs : 0 ≤ s) (ht : 1 ≤ t)
    (hc : 0 ≤ c) (il : bound L c) (ih : bound H c) :
    bound (s • (L + t • H)) (s*(2*c*t)) := by
  intro i j k
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,abs_mul,abs_of_nonneg hs]
  apply mul_le_mul_of_nonneg_left _ hs
  apply (abs_add_le _ _).trans
  have pt : 0 ≤ t := by linarith
  rw [abs_mul,abs_of_nonneg pt]
  linarith [il i j k,mul_le_mul_of_nonneg_left (ih i j k) pt,le_mul_of_one_le_right hc ht]

set_option maxHeartbeats 1200000 in
lemma buildUpper {T : Ten ι} {V : β → Block ι n} {M : ℕ} (matchT : matchesTarget V T)
    {F : Term → Ten ι} (eq : ∀ a y z i, (F a y z i:ℂ) = (M:ℂ)*coeffSet V a y z i)
    {t s Q u : ℝ} (ht : 0 < t) (e : t^(n+1) = Q*u)
    (A : Ten ι)
    (idA : A = (s*M) • T + (s/t^2) • (F .l0 + t • F .l1) +
        Q • ((s*u) • (F .h0 + t • F .h1))) :
    CP (liftC A) (Fintype.card β*(n+1)) ∧ sym A := by
  let c : ℂ := (s:ℂ)*M/(t:ℂ)^2
  have cp (y z i) : (A y z i:ℂ) =
      ∑ b : β × Fin (n+1), (V b.1).input t b.2 i * (V b.1).input t b.2 y *
        (c*(V b.1).output t b.2 z) := by
    rw [show (∑ b : β × Fin (n+1), (V b.1).input t b.2 i * (V b.1).input t b.2 y *
        (c*(V b.1).output t b.2 z)) =
        c * (∑ b : β × Fin (n+1), (V b.1).input t b.2 i * (V b.1).input t b.2 y *
        (V b.1).output t b.2 z) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    rw [productSum V matchT,idA]
    have h : (t:ℂ)^(n+3) = (Q:ℂ)*u*(t:ℂ)^2 := by
      rw [← show (t:ℂ)^(n+1) = (Q:ℂ)*u by exact_mod_cast e,← pow_add]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,eq,coeffSet,piece,h,c]
    have tn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp; ring
  refine ⟨⟨β × Fin (n+1),inferInstance,by simp,fun b => (V b.1).input t b.2,
    fun b => (V b.1).input t b.2,fun b i => c*(V b.1).output t b.2 i,cp⟩,?_⟩
  intro i j k
  apply Complex.ofReal_injective
  rw [cp,cp]; apply sum_congr rfl; intro b _; rw [mul_comm ((V b.1).input t b.2 k)]

lemma natWhole (n : ℕ) : whole (n:ℝ) := ⟨n,by simp⟩
lemma powWhole (n : ℕ) : whole ((2:ℝ)^n) := ⟨(2:ℤ)^n,by norm_cast⟩

set_option maxHeartbeats 1200000 in
theorem blockUpper {T : Ten ι} {V : β → Block ι n} {M : ℕ} (hn : 1 ≤ n)
    (it : integerRows T) (matchT : matchesTarget V T) (h : cleared V M) :
    ∃ K ≥ (1:ℝ), ∀ q ≥ 6, upperAt (((scaleGrid n:ℝ)*M) • T) (Fintype.card β*(n+1)) n q K := by
  obtain ⟨F,c,hc,bf,if',eq⟩ := realize h
  let s : ℝ := scaleGrid n
  have hs : 1 ≤ s := by unfold s scaleGrid; split <;> norm_num
  let K := s*2^n*(2*c)
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ (by norm_num))) (by linarith)
  refine ⟨K,hk,?_⟩
  intro q hq
  let t := value n q
  let Q : ℝ := 2^q
  obtain ⟨ht,_,up,u,v,e,g⟩ := gridReal hn hq
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have qp : 0 < Q := by unfold Q; positivity
  have sp : 0 ≤ s := by linarith
  have cp : 0 ≤ c := by linarith
  have hu : (u:ℝ) ≤ 2^n := le_of_mul_le_mul_left (e.symm.trans_le up) qp
  let E := (s/t^2) • (F .l0 + t • F .l1)
  let B := (s*u) • (F .h0 + t • F .h1)
  let T' := (s*M) • T
  let A := T'+E+Q • B
  have a : model T' A B E Q := fun _ _ => rfl
  obtain ⟨r,sa⟩ := buildUpper matchT eq tp e A rfl
  have iT : integerRows T' := fun i j k =>
    whole_mul (whole_mul (natWhole _) (natWhole _)) (it i j k)
  have tInt : whole t := powWhole _
  have iB : integerRows B :=
    sumGrid (whole_mul (natWhole _) (natWhole _)) tInt (if' _) (if' _)
  refine ⟨A,B,E,r,sa,a,iB,gridInt iT iB a (powWhole _) (powWhole _) ?_,
    gridInt iT iB a ?_  (powWhole _) ?_,?_,?_⟩
  · unfold E
    rw [smul_smul,← mul_div_assoc,show (2:ℝ)^q*s = t^2*v from g,mul_div_cancel_left₀ _ (by positivity)]
    exact sumGrid (natWhole _) tInt (if' _) (if' _)
  · rw [pow_two]; exact whole_mul tInt tInt
  · unfold E
    rw [smul_smul,show (value n q)^2 * (s/t^2) = s by change t^2 * (s/t^2) = s;field_simp]
    exact sumGrid (natWhole _) tInt (if' _) (if' _)
  · apply boundUp (sumBound (by positivity : 0 ≤ s*u) ht cp (bf .h0) (bf .h1))
    change s*u*(2*c*t) ≤ K*t
    unfold K; rw [← mul_assoc _ (2*c)]
    gcongr
  · apply boundUp (sumBound (by positivity : 0 ≤ s/t^2) ht cp (bf .l0) (bf .l1))
    change s/t^2*(2*c*t) ≤ K/t
    rw [le_div_iff₀ tp,show s/t^2*(2*c*t)*t = s*(2*c) by field_simp]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right sp (one_le_pow₀ (by norm_num)))
      (by positivity)

theorem rationalUpper {T : Ten ι} (it : integerRows T) (t : rationalDiag T)
    (dim : Fintype.card ι = l * (n+2)) (hn : 1 ≤ n) :
    ∃ L : ℕ, 0 < L ∧ ∃ K ≥ (1:ℝ), ∀ q ≥ 6, upperAt ((L:ℝ) • T) (l*(n+1)) n q K := by
  obtain ⟨V,M,e,p,h⟩ := rationalBlocks t dim
  refine ⟨scaleGrid n*M,mul_pos (by unfold scaleGrid;split <;> norm_num) p,?_⟩
  simpa using blockUpper hn it e h
end Saving
end

/-! ## Cyclic blocks and integral character sums -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
variable {n l : ℕ}

def root (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑(n+1))
def chi (n : ℕ) (i : Fin (n+1)) : ℂ := root n ^ i.val
def freq (n : ℕ) : ℂ := ((n+1:ℕ):ℂ)⁻¹

theorem characterSum (n k : ℕ) :
    ∑ i, freq n * chi n i^k = if n+1 ∣ k then (1:ℂ) else 0 := by
  have h : IsPrimitiveRoot (root n) (n+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have eq (i : Fin (n+1)) : chi n i^k = (root n^k)^i.val := by
    unfold chi; rw [← pow_mul,← pow_mul,mul_comm]
  simp only [eq,← mul_sum]
  by_cases d : n+1 ∣ k
  · have e := (h.pow_eq_one_iff_dvd k).mpr d
    have z : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [e,ite_eq_left d]; simp only [one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ z
  have ne := mt (h.pow_eq_one_iff_dvd k).mp d
  have e : (root n^k)^(n+1) = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow]
  rw [Fin.sum_univ_eq_sum_range (fun i => (root n^k)^i),geom_sum_eq ne,e,ite_eq_right d]
  simp

def twist (f : Fin (n+1) → ℂ) :=
  ∀ k : ℕ, ∃ z : ℤ, ∑ i, f i * chi n i^k = z
lemma twistShift {f : Fin (n+1) → ℂ} (h : twist f) (d : ℕ) :
    twist (fun i => f i * chi n i^d) := by
  intro k; simpa only [pow_add,mul_assoc] using h (d+k)
lemma twistBase (n : ℕ) : @twist n (fun _ => freq n) := by
  intro k; rw [characterSum]; split
  · exact ⟨1,by simp⟩
  exact ⟨0,by simp⟩
lemma twistZero (n : ℕ) : @twist n (fun _ => 0) := fun _ => ⟨0,by simp⟩

abbrev Cyc (l n : ℕ) := Fin l × Option (Fin (n+1))
def star (b : Fin l) (j : Cyc l n) : ℂ := if j = (b,none) then 1 else 0
def wave (b : Fin l) (i : Fin (n+1)) (j : Cyc l n) : ℂ :=
  if j.1 = b then j.2.elim 0 (fun k => chi n i^k.val) else 0
def cyclicBlock (n : ℕ) (b : Fin l) : Block (Cyc l n) n where
  j := star b
  f := wave b
  d := 1
  a := fun _ => freq n
  b := chi n
  w := fun i => freq n * chi n i
  moments := by
    intro k hk
    simp only [mul_assoc,← pow_succ',characterSum]
    by_cases e : k=n
    · simp [e]
    have h : ¬ n+1 ∣ k+1 := fun d => by have := Nat.le_of_dvd (by omega) d; omega
    simp [e,h]

theorem cyclicAdmit (b : Fin l) : Admits (cyclicBlock n b) twist := by
  refine ⟨?_,?_,twistBase n,?_,?_,?_,?_⟩
  · intro u v a b k; obtain ⟨s,hs⟩ := a k; obtain ⟨t,ht⟩ := b k
    exact ⟨s+t, by simp only [add_mul,sum_add_distrib,hs,ht,Int.cast_add]⟩
  · intro u v a b k; obtain ⟨s,hs⟩ := a k; obtain ⟨t,ht⟩ := b k
    exact ⟨s-t, by simp only [sub_mul,sum_sub_distrib,hs,ht,Int.cast_sub]⟩
  · simpa [cyclicBlock] using twistShift (twistBase n) 1
  · intro u h; simpa [cyclicBlock] using twistShift h 1
  · intro j u h; by_cases hj : j=(b,none) <;> simp [cyclicBlock,star,hj,h,twistZero]
  intro j u h
  rcases j with ⟨j,_|k⟩ <;> by_cases hj : j=b <;>
    simp [cyclicBlock,wave,hj,twistZero,twistShift h]

theorem cyclicCleared (l n : ℕ) : cleared (β:=Fin l) (cyclicBlock n) 1 := by
  intro t y z i
  have h (b : Fin l) := allAdmit (cyclicAdmit b) t y z i 0
  simp only [pow_zero,mul_one] at h
  choose a ha using h
  exact ⟨∑ b, a b,by simp [coeffSet,together,ha]⟩

def localC (y z i : Option (Fin (n+1))) : ℝ :=
  match y,z,i with
  | none,none,none => 1
  | some a,some b,some c => if n+1 ∣ c.val+a.val+b.val then 1 else 0
  | _,_,_ => 0

def cyclic (l n : ℕ) : Ten (Cyc l n) := fun y z i =>
  if i.1=y.1 ∧ y.1=z.1 then localC y.2 z.2 i.2 else 0

lemma cyclicLocal (b : Fin l) (y z i : Cyc l n) :
    (cyclicBlock n b).target y z i =
      if i.1=b ∧ y.1=b ∧ z.1=b then (localC y.2 z.2 i.2:ℂ) else 0 := by
  rcases y with ⟨a,y⟩; rcases z with ⟨c,z⟩; rcases i with ⟨d,i⟩
  by_cases hd : d=b
  · by_cases ha : a=b
    · by_cases hc : c=b
      · subst a; subst c; subst d
        cases y <;> cases z <;> cases i <;>
          simp [Block.target,cubeC,cyclicBlock,star,wave,localC,← pow_add,characterSum]
        split <;> simp_all
      simp [Block.target,cubeC,cyclicBlock,star,wave,hc]
    simp [Block.target,cubeC,cyclicBlock,star,wave,ha]
  simp [Block.target,cubeC,cyclicBlock,star,wave,hd]

theorem cyclicMatches (l n : ℕ) : matchesTarget (cyclicBlock n) (cyclic l n) := by
  intro y z i
  simp only [cyclicLocal]
  rw [sum_eq_single_of_mem i.1 (mem_univ _)]
  · by_cases h : i.1=y.1
    · by_cases g : y.1=z.1 <;> simp [cyclic,h,g,Ne.symm]
    simp [cyclic,h,Ne.symm h]
  intro b _ ne; simp [Ne.symm ne]

lemma cyclicInteger (l n : ℕ) : integerRows (cyclic l n) := by
  intro y z i
  suffices cyclic l n y z i = 1 ∨ cyclic l n y z i = 0 by
    exact this.elim (fun h => ⟨1,by simp [h]⟩) (fun h => ⟨0,by simp [h]⟩)
  unfold cyclic localC
  split
  · split <;> simp [em]
  simp
theorem cyclicUpper (l n : ℕ) (hn : 1 ≤ n) :
    ∃ K ≥ (1:ℝ), ∀ q ≥ 6, upperAt ((scaleGrid n:ℝ) • cyclic l n) (l*(n+1)) n q K := by
  simpa using blockUpper hn (cyclicInteger l n) (cyclicMatches l n) (cyclicCleared l n)
end Saving
end

/-! ## Nondegeneracy and exact rank before approximation -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
variable {l n : ℕ}

def complexDiag (T : Ten ι) := ∃ (v : Matrix ι ι ℂ) (d : ι → ℂ),
  v.det ≠ 0 ∧ (∀ j, d j ≠ 0) ∧
    ∀ y z i, (T y z i:ℂ) = ∑ j, d j * v j i * v j y * v j z

lemma rationalComplex {T : Ten ι} (h : rationalDiag T) : complexDiag T := by
  obtain ⟨v,d,hv,hd,e⟩ := h
  refine ⟨(Rat.castHom ℂ).mapMatrix v,fun i => d i,?_,fun i => by change (d i:ℂ) ≠ 0;exact_mod_cast hd i,?_⟩
  · rw [← RingHom.map_det]
    change (v.det:ℂ) ≠ 0
    exact_mod_cast hv
  intro i j k; simp [e]

theorem diagRegular {T : Ten ι} (h : complexDiag T) : nonsingular T := by
  obtain ⟨v,d,hv,hd,e⟩ := h
  intro w hw
  by_contra! b
  let u := fun j => (w j:ℂ)
  let a := fun j => d j * (v *ᵥ u) j ^ 2
  have z : vᵀ *ᵥ a = 0 := by
    funext k
    have x := congrArg Complex.ofReal (b k)
    simp only [conv,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero,e,sum_mul] at x
    change ∑ j, v j k * (d j * (v *ᵥ u) j ^ 2) = 0
    rw [← x]
    conv_rhs =>
      arg 2; ext
      rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro j _
    rw [pow_two]
    simp only [mulVec,dotProduct,mul_sum,sum_mul,u]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro y _
    ring
  have ha := eq_zero_of_mulVec_eq_zero (show vᵀ.det ≠ 0 by simpa) z
  have h' : v *ᵥ u = 0 := by
    funext i
    have nz : d i * (v *ᵥ u) i ^ 2 = 0 := congrFun ha i
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp nz).resolve_left (hd i))
  have eq := eq_zero_of_mulVec_eq_zero hv h'
  exact hw (funext fun i => Complex.ofReal_eq_zero.mp (congrFun eq i))

def waveMatrix (l n : ℕ) : Matrix (Cyc l n) (Cyc l n) ℂ :=
  Matrix.of fun p => p.2.elim (star p.1) (wave p.1)

lemma waveInv (l n : ℕ) : (waveMatrix l n).det ≠ 0 := by
  intro z
  obtain ⟨u,hu,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  have h : IsPrimitiveRoot (root n) (n+1) := Complex.isPrimitiveRoot_exp _ (by omega)
  have ne : (vandermonde (chi n)).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr
    (fun i j eq => Fin.ext (h.pow_inj i.isLt j.isLt eq))
  apply hu
  funext p
  rcases p with ⟨b,_|j⟩
  · have a := congrFun e (b,none)
    simpa [mulVec,dotProduct,waveMatrix,star] using a
  have v : vandermonde (chi n) *ᵥ (fun k => u (b,some k)) = 0 := by
    funext i
    have a := congrFun e (b,some i)
    simpa [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_option,waveMatrix,wave,
      vandermonde_apply,ite_mul] using a
  exact congrFun (eq_zero_of_mulVec_eq_zero ne v) j

theorem cyclicComplex (l n : ℕ) : complexDiag (cyclic l n) := by
  let d : Cyc l n → ℂ := fun p => p.2.elim 1 (fun _ => freq n)
  refine ⟨waveMatrix l n,d,waveInv l n,?_,?_⟩
  · rintro ⟨i,_|k⟩ <;> simp [d,freq]
    exact_mod_cast Nat.succ_ne_zero n
  intro y z i
  rw [cyclicMatches l n y z i,Fintype.sum_prod_type]
  apply sum_congr rfl; intro b _
  rw [Fintype.sum_option]
  simp [d,waveMatrix,cyclicBlock,Block.target,cubeC,mul_assoc]

lemma nonsingularScale {T : Ten ι} (h : nonsingular T) {s : ℝ} (hs : s ≠ 0) :
    nonsingular (s • T) := by
  intro w hw
  obtain ⟨z,hz⟩ := h w hw
  refine ⟨z,?_⟩
  have e : conv (s • T) w z = s • conv T w z := by
    funext i; simp only [conv,Pi.smul_apply,smul_dotProduct]
  rw [e,smul_dotProduct,smul_eq_mul]; exact mul_ne_zero hs hz

lemma originalRank {T : Ten ι} (h : complexDiag T) :
    CP (liftC T) (Fintype.card ι) ∧ ∀ m, border T m → Fintype.card ι ≤ m := by
  have ns := diagRegular h
  obtain ⟨v,d,_,_,e⟩ := h
  refine ⟨⟨ι,inferInstance,le_rfl,fun i => d i • v i,v.row,v.row,e⟩,?_⟩
  intro m rk
  obtain ⟨J,u,b,c⟩ := frame _ (Set.finite_range _) _ (borderCap rk)
  by_contra! lt
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < J.card by omega)
  have ne : u i ≠ 0 := by
    intro h
    have z := c.unit i hi i hi
    simp [h] at z
  obtain ⟨z,hz⟩ := ns _ ne
  have eq : conv T (u i) z = 0 := funext fun j => c.ker i hi _ (rowMem T j z)
  exact hz (by rw [eq,zero_dotProduct])
end Saving
end

/-! ## Frobenius norm, scale comparison and quantified statements -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
variable {l n : ℕ}

def fro (T : Ten ι) := Real.sqrt (∑ p : ι × ι × ι, (T p.1 p.2.1 p.2.2)^2)

lemma froBound (T : Ten ι) : bound T (fro T) := by
  intro i j k
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f:=fun p : ι × ι × ι => (T p.1 p.2.1 p.2.2)^2)
    (fun _ _ => sq_nonneg _) (mem_univ (i,j,k)))

lemma froUpper {T : Ten ι} {H : ℝ} (h : bound T H) (hp : 0 ≤ H) :
    fro T ≤ Real.sqrt ((D ι)^3)*H := by
  unfold fro
  rw [← Real.sqrt_sq hp,← Real.sqrt_mul (by unfold D; positivity)]
  apply Real.sqrt_le_sqrt
  have eq : (D ι)^3 * H^2 = ∑ _ : ι × ι × ι, H^2 := by
    simp only [D,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]; ring
  rw [eq]
  apply sum_le_sum; intro p _
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h _ _ _) _

lemma froPos {T : Ten ι} (ns : nonsingular T) (h : 0 < Fintype.card ι) : 0 < fro T := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp h
  obtain ⟨z,hz⟩ := ns (eps i) (by intro e; have := congrFun e i; simp [eps] at this)
  by_contra! b
  have he (a k j) : T a k j = 0 := abs_nonpos_iff.mp ((froBound T a k j).trans b)
  exact hz (by simp [conv,dotProduct,he])

def rootScale (n q : ℕ) : ℝ := ((2:ℝ)^q)^(((n+1:ℕ):ℝ)⁻¹)
lemma scaleEq (n q : ℕ) : (rootScale n q)^(n+1) = (2:ℝ)^q :=
  Real.rpow_inv_natCast_pow (by positivity) (by omega)
lemma scaleOne (n q : ℕ) : 1 ≤ rootScale n q := by
  apply le_of_pow_le_pow_left₀ (n:=n+1) (by omega) (by unfold rootScale; positivity)
  rw [one_pow,scaleEq]; exact one_le_pow₀ (by norm_num)
lemma scaleLe (n q : ℕ) : rootScale n q ≤ (2:ℝ)^q := by
  rw [← scaleEq n q]
  exact le_self_pow₀ (scaleOne n q) (by omega)
lemma scaleEventually (n : ℕ) (K : ℝ) :
    ∃ q₀ : ℕ, ∀ q ≥ q₀, K < rootScale n q := by
  obtain ⟨a,h⟩ := pow_unbounded_of_one_lt (K^(n+1)) (by norm_num : (1:ℝ)<2)
  refine ⟨a,?_⟩; intro q hq
  by_contra! b
  have e := pow_le_pow_left₀ (by unfold rootScale; positivity) b (n+1)
  rw [scaleEq] at e
  exact h.not_ge ((pow_le_pow_right₀ (by norm_num) hq).trans e)

lemma scalePair (n q l : ℕ) : rootScale n q ^ (l*(n+1)) = ((2:ℝ)^q)^l := by
  rw [mul_comm l,pow_mul,scaleEq]

lemma comparable (hn : 1 ≤ n) {q : ℕ} (hq : 6 ≤ q) :
    rootScale n q ≤ value n q ∧ value n q ≤ 2 * rootScale n q := by
  obtain ⟨a,b,c,_⟩ := gridReal hn hq
  have h := scaleOne n q
  constructor
  · exact le_of_pow_le_pow_left₀ (n:=n+1) (by omega) (by linarith) (by rw [scaleEq]; exact b)
  apply le_of_pow_le_pow_left₀ (n:=n+1) (by omega) (by linarith)
  rw [mul_pow,scaleEq,mul_comm]
  exact c.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))

/-- The upper bound uses an actual CP decomposition and an explicit grid exponent. -/
def attainable (T : Ten ι) (m n : ℕ) :=
  ∃ C ≥ (1:ℝ), ∀ q ≥ 6, ∃ A B E : Ten ι, CP (liftC A) m ∧ sym A ∧
    model T A B E (2^q) ∧ integerRows B ∧ integerRows ((2:ℝ)^q • A) ∧
    integerRows ((2:ℝ)^(2*stepGrid n q) • A) ∧
    bound B (C*rootScale n q) ∧ fro E * rootScale n q ≤ C * fro T

/-- For any fixed height multiplier, beyond a threshold even border rank m-1 is excluded. -/
def heightLaw (T : Ten ι) (m n : ℕ) :=
  ∀ M : ℝ, 1 ≤ M → ∃ W ≥ (1:ℝ), ∃ η > (0:ℝ), ∃ q₀ : ℕ, ∀ q ≥ q₀,
    ∀ {A B E : Ten ι} {H : ℝ}, border A m → sym A → model T A B E (2^q) →
    integerRows B → bound B H → 1 ≤ H → fro E ≤ η * fro T →
    rootScale n q ≤ W * H ∧ (H ≤ M*rootScale n q → ¬border A (m-1))

/-- The precision assertion is an additive bound on the number of bits for every grid. -/
def precisionLaw (T : Ten ι) (m n : ℕ) :=
  ∀ M : ℝ, 1 ≤ M → ∃ W ≥ (1:ℝ), ∃ a q₀ : ℕ, ∀ q ≥ q₀,
    ∀ {A B E : Ten ι}, border A m → sym A → model T A B E (2^q) →
    integerRows B → bound B (M*rootScale n q) →
    fro T ≤ rootScale n q * fro E * W ∧
      (fro E * rootScale n q ≤ M * fro T → ∀ p : ℕ,
        integerRows ((2:ℝ)^p • A) → 2*q ≤ (p+a)*(n+1))

lemma attainableOf {T : Ten ι} {m : ℕ} (hn : 1 ≤ n) (pt : 0 < fro T)
    (h : ∃ K ≥ (1:ℝ), ∀ q ≥ 6, upperAt T m n q K) : attainable T m n := by
  obtain ⟨K,hK,b⟩ := h
  let C := max (2*K) (Real.sqrt ((D ι)^3)*K / fro T)
  have c : 2*K ≤ C := le_max_left _ _
  have d : Real.sqrt ((D ι)^3)*K ≤ C*fro T := (div_le_iff₀ pt).mp (le_max_right _ _)
  refine ⟨C,by linarith,?_⟩
  intro q hq
  obtain ⟨A,B,E,r,s,a,ib,iq,it,hb,he⟩ := b q hq
  obtain ⟨e,g⟩ := comparable hn hq
  have p := scaleOne n q
  have kp : 0 ≤ K := by linarith
  have tp : 0 < value n q := by linarith
  refine ⟨A,B,E,r,s,a,ib,iq,?_,boundUp hb ?_,?_⟩
  · rw [mul_comm 2, pow_mul]; exact it
  · exact (mul_le_mul_of_nonneg_left g kp).trans (by
      rw [← mul_assoc,mul_comm K]; exact mul_le_mul_of_nonneg_right c (by linarith))
  have z := froUpper he (by positivity)
  have ep : 0 ≤ fro E := Real.sqrt_nonneg _
  calc
    _ ≤ fro E * value n q := mul_le_mul_of_nonneg_left e ep
    _ ≤ Real.sqrt ((D ι)^3)*(K/value n q)*value n q :=
      mul_le_mul_of_nonneg_right z tp.le
    _ = Real.sqrt ((D ι)^3)*K := by rw [mul_assoc,div_mul_cancel₀ _ tp.ne']
    _ ≤ _ := d
end Saving
end

/-! ## Asymptotic lower bounds and the number of fractional bits -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
variable {l n : ℕ}
lemma dimSplit (dim : Fintype.card ι = l*(n+2)) : Fintype.card ι = l*(n+1)+l := by
  rw [dim]; ring

set_option maxHeartbeats 1000000 in
theorem heightSharp {T : Ten ι} (ns : nonsingular T) (hl : 1 ≤ l)
    (dim : Fintype.card ι = l*(n+2)) : heightLaw T (l*(n+1)) n := by
  intro M hM
  have hm : 1 ≤ l*(n+1) := Nat.mul_pos hl (Nat.succ_pos _)
  have dim' := dimSplit dim
  have pt := froPos ns (by omega)
  obtain ⟨d,pd,sd⟩ := uniform ns
  have dp : 0 < D ι := by unfold D; exact_mod_cast (show 0 < Fintype.card ι by omega)
  let c := fro T + fro T
  have cp : 0 ≤ c := by unfold c; positivity
  let K := fac ι (1+D ι*c+D ι*c/(d/2))
  let W := max 1 K
  let η := min 1 (d/2 / (D ι * D ι * fro T))
  have hη : 0 < η := by unfold η;positivity
  obtain ⟨a,ha⟩ := scaleEventually n (K*M^(l*(n+1)-1))
  have hw : 1 ≤ W := le_max_left _ _
  refine ⟨W,hw,η,hη,a,?_⟩
  intro q hq A B E H r s v ib hb hh he
  have e : fro E ≤ fro T := he.trans
    (mul_le_of_le_one_left pt.le (min_le_left _ _))
  have eq : D ι*(D ι*fro E) ≤ d/2 := by
    calc
      _ ≤ D ι*(D ι*(η*fro T)) := by gcongr
      _ = η*(D ι*D ι*fro T) := by ring
      _ ≤ _ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have st := stable sd (froBound E) eq
  have b : bound (T+E) c := boundAdd (froBound T) (boundUp (froBound E) e)
  have sx := scaleOne n q
  have sq : 1 ≤ (2:ℝ)^q := one_le_pow₀ (by norm_num)
  have hp : 0 ≤ H := by linarith
  have sc := scalePair n q l
  constructor
  · have z := volumeHeight (borderCap r) s v b st (by positivity) cp ib hb hh sq l dim'
    apply le_of_pow_le_pow_left₀ (n:=l*(n+1)) (by omega) (mul_nonneg (by linarith) hp)
    rw [mul_pow,sc]
    exact z.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_self_pow₀ hw (by omega))) (by positivity))
  intro ch
  exact rankTight dim' hm sc s v b st (by positivity) cp ib hb hh sq (by linarith) ch
    ((ha q hq).trans_le (le_mul_of_one_le_right (by linarith) sq))

lemma bitsLower {n p a q : ℕ} {W : ℝ} (hw : W < (2:ℝ)^a)
    (h : (rootScale n q)^2 < (2:ℝ)^p*W) : 2*q ≤ (p+a)*(n+1) := by
  have b := h.trans (mul_lt_mul_of_pos_left hw (by positivity))
  rw [← pow_add] at b
  have pow := pow_le_pow_left₀ (sq_nonneg _) b.le (n+1)
  rw [← pow_mul,← pow_mul,mul_comm 2,pow_mul,scaleEq,← pow_mul,mul_comm q] at pow
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp pow

set_option maxHeartbeats 1000000 in
theorem precisionSharp {T : Ten ι} (h : rationalDiag T) (hl : 1 ≤ l)
    (dim : Fintype.card ι = l*(n+2)) : precisionLaw T (l*(n+1)) n := by
  intro M hM
  have hm : 1 ≤ l*(n+1) := Nat.mul_pos hl (Nat.succ_pos _)
  have dim' := dimSplit dim
  have pt := froPos (diagRegular (rationalComplex h)) (by omega)
  let R := max M (M*fro T)
  have mr : M ≤ R := le_max_left _ _
  have pr : M*fro T ≤ R := le_max_right _ _
  obtain ⟨L,W,hL,_,g⟩ := rationalLower h dim' hm hl R (hM.trans mr)
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt W (by norm_num : (1:ℝ)<2)
  obtain ⟨q₀,hq₀⟩ := scaleEventually n L
  let C := max 1 (W*fro T)
  have cp : 1 ≤ C := le_max_left _ _
  have cw : W*fro T ≤ C := le_max_right _ _
  refine ⟨C,cp,a,q₀,?_⟩
  intro q hq A B E r s v ib hb
  have sx := scaleOne n q
  have ep : 0 ≤ fro E := Real.sqrt_nonneg _
  by_cases eq : fro E * rootScale n q ≤ M * fro T
  · obtain ⟨_,_,be,bp⟩ := g (hq₀ q hq) (scaleLe n q) (scalePair n q l)
      r s v ib hb (one_le_mul_of_one_le_of_one_le hM sx)
      (mul_le_mul_of_nonneg_right mr (by linarith)) (froBound E) ep (eq.trans pr)
    constructor
    · calc
        _ ≤ rootScale n q * fro E * W * fro T := le_mul_of_one_le_left pt.le be.le
        _ = rootScale n q * fro E * (W * fro T) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left cw (mul_nonneg (by linarith) ep)
    intro _ p ip
    exact bitsLower ha (bp _ (p+q) (by positivity) (by rw [pow_add]) ip)
  refine ⟨?_,fun e => False.elim (eq e)⟩
  have p := (le_mul_of_one_le_left pt.le hM).trans (le_of_not_ge eq)
  rw [mul_comm] at p
  exact p.trans (le_mul_of_one_le_right (pt.le.trans p) cp)

lemma rationalScale {T : Ten ι} (t : rationalDiag T) {L : ℕ} (h : 0 < L) :
    rationalDiag ((L:ℝ) • T) := by
  obtain ⟨v,d,a,b,e⟩ := t
  refine ⟨v,fun i => L*d i,a,fun i => mul_ne_zero (by positivity) (b i),?_⟩
  intro y z i
  simp only [Pi.smul_apply,smul_eq_mul,e,Rat.cast_mul,Rat.cast_natCast,mul_sum,mul_assoc]

end Saving
end

/-! ## Theorems A and B -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

def fullRank (T : Ten ι) :=
  CP (liftC T) (Fintype.card ι) ∧ ∀ m, border T m → Fintype.card ι ≤ m

/-- Quantified version of Theorem A. The parameter r in the paper is n+1.
The lower bounds hold in the unscaled coordinates and again at the constructed scale. -/
theorem theoremA {T : Ten ι} {l n : ℕ} (t : rationalDiag T) (it : integerRows T)
    (hl : 1 ≤ l) (hn : 1 ≤ n) (dim : Fintype.card ι = l*(n+2)) :
    fullRank T ∧ heightLaw T (l*(n+1)) n ∧ precisionLaw T (l*(n+1)) n ∧
      ∃ L : ℕ, 0 < L ∧ fullRank ((L:ℝ) • T) ∧
        attainable ((L:ℝ) • T) (l*(n+1)) n ∧ heightLaw ((L:ℝ) • T) (l*(n+1)) n ∧
        precisionLaw ((L:ℝ) • T) (l*(n+1)) n := by
  obtain ⟨L,hL,h⟩ := rationalUpper it t dim hn
  have s := rationalScale t hL
  have ns := diagRegular (rationalComplex s)
  have hp : 0 < Fintype.card ι := by rw [dim]; positivity
  exact ⟨originalRank (rationalComplex t),heightSharp (diagRegular (rationalComplex t)) hl dim,
    precisionSharp t hl dim,L,hL,originalRank (rationalComplex s),
    attainableOf hn (froPos ns hp) h,heightSharp ns hl dim,precisionSharp s hl dim⟩

def cyclicTarget (l n : ℕ) := (scaleGrid n:ℝ) • cyclic l n

lemma cyclicScaledComplex (l n : ℕ) : complexDiag (cyclicTarget l n) := by
  obtain ⟨v,d,a,b,e⟩ := cyclicComplex l n
  have p : 0 < scaleGrid n := by unfold scaleGrid; split <;> norm_num
  refine ⟨v,fun i => scaleGrid n*d i,a,fun i => mul_ne_zero (by positivity) (b i),?_⟩
  intro y z i
  simp only [cyclicTarget,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_natCast,e,mul_sum,mul_assoc]

/-- Theorem B, with a single factor 2 only when r=2. No claim of a precision
or error lower bound is made for the general cyclic family. -/
theorem theoremB (l n : ℕ) (hl : 1 ≤ l) (hn : 1 ≤ n) :
    fullRank (cyclicTarget l n) ∧ attainable (cyclicTarget l n) (l*(n+1)) n ∧
    heightLaw (cyclicTarget l n) (l*(n+1)) n := by
  have dim : Fintype.card (Cyc l n) = l*(n+2) := by simp [Cyc]
  have hp : 0 < Fintype.card (Cyc l n) := by rw [dim]; positivity
  have c := cyclicScaledComplex l n
  have ns := diagRegular c
  exact ⟨originalRank c,attainableOf hn (froPos ns hp) (cyclicUpper l n hn),
    heightSharp ns hl dim⟩

/-- Integer form of the construction's additive rounding error. -/
theorem rounding {n q : ℕ} (hn : 1 ≤ n) (hq : 6 ≤ q) :
    2*q ≤ (2*stepGrid n q)*(n+1) ∧ (2*stepGrid n q)*(n+1) < 2*q+2*(n+1) := by
  obtain ⟨a,b,_⟩ := gridBounds hn hq
  rw [mul_assoc]; omega
end Saving
end

#print axioms Saving.gridBounds
#print axioms Saving.characterSum
#print axioms Saving.cyclicCleared
#print axioms Saving.cyclicMatches
#print axioms Saving.rationalUpper
#print axioms Saving.cyclicUpper
#print axioms Saving.diagRegular
#print axioms Saving.originalRank
#print axioms Saving.heightSharp
#print axioms Saving.precisionSharp
#print axioms Saving.rounding
#print axioms Saving.theoremA
#print axioms Saving.theoremB
