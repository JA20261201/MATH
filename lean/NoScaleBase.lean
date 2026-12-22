import UniformBlocks
import NoScaleCore
import RankSavingScale

/-! An unscaled construction on every rationally diagonalizable target.
The large correction is fixed before rounding the third factors. -/
noncomputable section
open Finset
namespace Saving.NoScale
variable {ι : Type} {n l q : ℕ}

abbrev Idx (l n : ℕ) := Fin l × Fin (n+1)
def inputs (V : Fin l → Block ι n) (t : ℝ) (b : Idx l n) (i : ι) :=
  ((V b.1).input t b.2 i).re
def outputs (V : Fin l → Block ι n) (t : ℝ) (b : Idx l n) (z : ι) :=
  ((V b.1).output t b.2 z).re
def coeff (V : Fin l → Block ι n) (a : Term) : Ten ι :=
  fun y z i => (coeffSet V a y z i).re

variable {V : Fin l → Block ι n}

lemma actualInputs (hb : ∀ b k, (V b).b k = (k.val:ℂ))
    (hj : ∀ b i, ∃ z : ℤ, (V b).j i = z)
    (hf : ∀ b k i, ∃ z : ℤ, (V b).f k i = z) (t : ℝ) (b : Idx l n) (i : ι) :
    ∃ u v : ℤ, (V b.1).input t b.2 i = ((t*u+v : ℝ):ℂ) ∧
      inputs V t b i = t*u+v := by
  obtain ⟨x,hx⟩ := hj b.1 i
  obtain ⟨y,hy⟩ := hf b.1 b.2 i
  have e : (V b.1).input t b.2 i = ((t*y+(x-b.2.val*y:ℤ):ℝ):ℂ) := by
    unfold Block.input
    rw [hb,hx,hy]; push_cast; ring
  exact ⟨y,x-b.2.val*y,e,by simp [inputs,e]⟩

lemma inputSize [Fintype ι] (hb : ∀ b k, (V b).b k = (k.val:ℂ))
    (hj : ∀ b i, ∃ z : ℤ, (V b).j i = z)
    (hf : ∀ b k i, ∃ z : ℤ, (V b).f k i = z) :
    ∃ K ≥ (1:ℝ), ∀ t ≥ (1:ℝ), whole t →
      (∀ b i, whole (inputs V t b i)) ∧ (∀ b i, |inputs V t b i| ≤ K*t) := by
  have intInputs := actualInputs hb hj hf
  choose x hx using hf
  choose y hy using hj
  obtain ⟨c,hc,xc⟩ := bounded (fun p : Idx l n × ι => (x p.1.1 p.1.2 p.2:ℝ))
  obtain ⟨d,hd,yd⟩ := bounded (fun p : Idx l n × ι =>
    (y p.1.1 p.2:ℝ) - p.1.2.val * (x p.1.1 p.1.2 p.2:ℝ))
  refine ⟨c+d,by linarith,?_⟩
  intro t ht it
  constructor
  · intro b i
    obtain ⟨u,v,_,e⟩ := intInputs t b i
    rw [e]
    exact whole_add (whole_mul it ⟨u,rfl⟩) ⟨v,rfl⟩
  intro b i
  have e : inputs V t b i = t*(x b.1 b.2 i:ℝ) +
      ((y b.1 i:ℝ) - b.2.val * (x b.1 b.2 i:ℝ)) := by
    simp [inputs,Block.input,hb,hx,hy];ring
  rw [e,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by linarith : 0 < t),mul_comm t]
  exact add_le_add (mul_le_mul_of_nonneg_right (xc (b,i)) (by linarith))
    ((yd (b,i)).trans (le_mul_of_one_le_right (by linarith) ht))

lemma realExpansion [Fintype ι] [DecidableEq ι] {T : Ten ι} (mt : matchesTarget V T)
    (hb : ∀ b k, (V b).b k = (k.val:ℂ))
    (hj : ∀ b i, ∃ z : ℤ, (V b).j i = z)
    (hf : ∀ b k i, ∃ z : ℤ, (V b).f k i = z) (t : ℝ) (y z i : ι) :
    (∑ b, inputs V t b i * inputs V t b y * outputs V t b z) =
      coeff V .l0 y z i + t*coeff V .l1 y z i + t^2*T y z i +
      t^(n+3)*(coeff V .h0 y z i + t*coeff V .h1 y z i) := by
  have r := congrArg Complex.re (productSum V mt t y z i)
  have e (b : Idx l n) (j : ι) : (V b.1).input t b.2 j = (inputs V t b j:ℂ) := by
    obtain ⟨_,_,a,c⟩ := actualInputs hb hj hf t b j
    rw [a,c]
  have re_mul (x : ℝ) (z : ℂ) : ((x:ℂ)*z).re=x*z.re := by simp
  simp only [e,Complex.re_sum,Complex.add_re,← Complex.ofReal_pow,re_mul,
    Complex.ofReal_re,← Complex.ofReal_mul] at r
  exact r

lemma coeffBound [Fintype ι] (V : Fin l → Block ι n) :
    ∃ c ≥ (1:ℝ), ∀ a, bound (coeff V a) c := by
  obtain ⟨c,h,g⟩ := bounded (fun x : Term × ι × ι × ι => coeff V x.1 x.2.1 x.2.2.1 x.2.2.2)
  exact ⟨c,h,fun a y z i => g (a,y,z,i)⟩

lemma coeffInt {a : Term} (h : ∀ y z i, ∃ u : ℤ, coeffSet V a y z i = u) :
    integerRows (coeff V a) := by
  intro y z i
  obtain ⟨u,hu⟩ := h y z i
  exact ⟨u,by simp [coeff,hu]⟩

variable [Fintype ι] [DecidableEq ι]

def rawUpper (T : Ten ι) (m n : ℕ) :=
  ∃ C ≥ (1:ℝ), ∀ q ≥ 6, ∃ A B E : Ten ι, CP (liftC A) m ∧ sym A ∧
    model T A B E (2^q) ∧ integerRows B ∧ integerRows ((2:ℝ)^q • A) ∧
    integerRows ((2:ℝ)^(bits n q) • A) ∧
    bound B (C*value n q) ∧ bound E (C/value n q)

set_option maxHeartbeats 1600000 in
theorem build {T : Ten ι} (hn : 2 ≤ n) (td : rationalDiag T)
    (dim : Fintype.card ι = l*(n+2)) : rawUpper T (l*(n+1)) n := by
  obtain ⟨V,mt,hb,hj,hf,hi,hg⟩ := uniformBlocks td dim
  obtain ⟨K,hk,input⟩ := inputSize hb hj hf
  obtain ⟨c,hc,bc⟩ := coeffBound V
  let L := (Fintype.card (Idx l n):ℝ)*(4*K^2)
  let C := (2:ℝ)^n*(2*c) + (2*c+L)
  have lp : 0 ≤ L := by unfold L; positivity
  have hl : 2*c + L ≤ C := le_add_of_nonneg_left (by positivity)
  have hh : (2:ℝ)^n*(2*c) ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,by linarith,?_⟩
  intro q hq
  let t := value n q
  obtain ⟨ht,it,R,hr,tr,g,v,vq⟩ := grid hn hq
  have pt : 0 < t := lt_of_lt_of_le zero_lt_one ht
  obtain ⟨ix,bx⟩ := input t ht it
  obtain ⟨A,Z,r,s,iA,bz,ae⟩ := roundCP (inputs V t) (outputs V t)
    pt hr tr (show 0 ≤ K by linarith) ix bx
  obtain ⟨_,_,hmax,u,_,e,_⟩ := gridReal (n:=n) (by omega) hq
  let B := (u:ℝ) • (coeff V .h0 + t • coeff V .h1)
  let E := (1/t^2) • (coeff V .l0 + t • coeff V .l1 + Z)
  have iB : integerRows B := sumGrid (natWhole u) it (coeffInt hi) (coeffInt hg)
  rw [← g] at iA
  refine ⟨A,B,E,by simpa [Idx] using r,s,?_,iB,?_,iA,?_,?_⟩
  · intro y z; funext i
    have u₁ := ae y z i
    have pow : t^(n+3) = (2:ℝ)^q*u*t^2 := by rw [← e,← pow_add]
    rw [realExpansion mt hb hj hf,pow] at u₁
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,B,E]
    apply mul_left_cancel₀ (show t^2 ≠ 0 by positivity)
    rw [u₁]
    field_simp
    ring
  · rw [vq,mul_comm ((2:ℝ)^bits n q),mul_smul]
    exact fun i j k => whole_mul (natWhole v) (iA i j k)
  · apply boundUp (sumBound (Nat.cast_nonneg u) ht (by linarith : 0 ≤ c) (bc .h0) (bc .h1))
    have hu : (u:ℝ) ≤ 2^n := le_of_mul_le_mul_left (e.symm.trans_le hmax) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hu (by positivity)).trans hh) pt.le
  intro y z i
  have b := sumBound (show (0:ℝ) ≤ 1 by norm_num) ht (by linarith : 0 ≤ c)
    (bc .l0) (bc .l1) y z i
  rw [one_smul,one_mul] at b
  change |1/t^2 * ((coeff V .l0 + t • coeff V .l1) y z i + Z y z i)| ≤ C/t
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1/t^2)]
  calc
    _ ≤ 1/t^2 * (2*c*t+L*t) := mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add b (bz y z i))) (by positivity)
    _ = (2*c+L)/t := by field_simp
    _ ≤ C/t := div_le_div_of_nonneg_right hl pt.le
end Saving.NoScale
end

#print axioms Saving.NoScale.realExpansion
#print axioms Saving.NoScale.build
