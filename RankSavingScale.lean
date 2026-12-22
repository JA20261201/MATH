import RankSavingBlocks

/-! ## Consecutive nodes and factorial denominators -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
namespace WalshScale
variable {n l d : ℕ}

lemma leading {w : Fin (n+1) → ℂ} {c : ℂ}
    (mom : ∀ k ≤ n, ∑ i, w i * (i.val:ℂ)^k = if k=n then c else 0)
    (f : ℕ → ℂ) :
    ∑ i, w i * ∏ j ∈ range n, ((i.val:ℂ)-f j) = c := by
  have h (k m : ℕ) (hk : m+k ≤ n) :
      ∑ i, w i * (i.val:ℂ)^m * ∏ j ∈ range k, ((i.val:ℂ)-f j) =
        if m+k=n then c else 0 := by
    induction k generalizing m with
    | zero => simpa using mom m hk
    | succ k ih =>
      have a := ih (m+1) (by omega)
      have b := ih m (by omega)
      rw [ite_eq_right (by omega : m+k ≠ n)] at b
      rw [show m+k.succ=m+1+k by omega,← a]
      have eq := congrArg (fun y : ℂ => f k*y) b
      simp only [mul_sum,mul_zero] at eq
      conv_rhs => rw [← sub_zero (∑ i, _),← eq,← sum_sub_distrib]
      apply sum_congr rfl; intro i _
      rw [prod_range_succ,pow_succ]; ring
  simpa using h n 0 (by omega)

lemma integralWeight {w : Fin (n+1) → ℂ}
    (mom : ∀ k ≤ n, ∑ i, w i * (i.val:ℂ)^k = if k=n then ((2:ℂ)^d)⁻¹ else 0)
    (a : Fin (n+1)) : ∃ z : ℤ, (2:ℂ)^d * n.factorial * w a = z := by
  let f := fun j : ℕ => if j < a.val then (j:ℂ) else j+1
  have e := leading mom f
  rw [sum_eq_single_of_mem a (mem_univ _)] at e
  · have h₁ : ∏ j ∈ range a.val, ((a.val:ℂ)-f j) = a.val.factorial := by
      rw [← Nat.descFactorial_self,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
      apply prod_congr rfl; intro j hj
      rw [Nat.cast_sub (mem_range.mp hj).le]; simp [f,mem_range.mp hj]
    have h₂ : ∏ j ∈ range (n-a.val), ((a.val:ℂ)-f (a.val+j)) =
        (-1:ℂ)^(n-a.val) * (n-a.val).factorial := by
      rw [← Nat.one_ascFactorial,Nat.ascFactorial_eq_prod_range,Nat.cast_prod,
        ← card_range (n-a.val),← prod_const]
      simp only [card_range]
      rw [← prod_mul_distrib]
      apply prod_congr rfl; intro j _
      simp [f];ring
    conv_lhs at e =>
      arg 2
      arg 1
      rw [← Nat.add_sub_of_le (show a.val ≤ n by omega)]
    rw [prod_range_add,h₁,h₂] at e
    have q := Nat.add_choose_mul_factorial_mul_factorial a.val (n-a.val)
    rw [Nat.add_sub_of_le (by omega : a.val ≤ n)] at q
    refine ⟨(-1:ℤ)^(n-a.val)*n.choose (n-a.val),?_⟩
    have g : (2:ℂ)^d * (w a * (a.val.factorial *
        ((-1:ℂ)^(n-a.val)*(n-a.val).factorial))) = 1 := by
      rw [e,mul_inv_cancel₀ (by positivity)]
    have s : ((-1:ℂ)^(n-a.val))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];simp
    rw [← q];push_cast
    linear_combination (n.choose (n-a.val):ℂ)*(-1:ℂ)^(n-a.val)*g -
      ((2:ℂ)^d*w a*a.val.factorial*(n-a.val).factorial*n.choose (n-a.val))*s
  intro i _ hi
  rw [mul_eq_zero]
  right
  by_cases h : i.val < a.val
  · exact prod_eq_zero (i:=i.val) (mem_range.mpr (by omega)) (by simp [f,h])
  apply prod_eq_zero (i:=i.val-1) (mem_range.mpr (by omega))
  have h' : a.val < i.val := by omega
  simp [f,show ¬ i.val-1 < a.val by omega,Nat.cast_sub (by omega : 1 ≤ i.val)]

def integralSeq (M : ℕ) (v : Fin (n+1) → ℂ) := ∀ k, ∃ z : ℤ, M * v k = z

lemma mulSeq {M : ℕ} {v u : Fin (n+1) → ℂ}
    (h : integralSeq M v) (e : ∀ k, ∃ z : ℤ, u k = z) : integralSeq M (fun k => v k*u k) := by
  intro k
  obtain ⟨a,ha⟩ := h k; obtain ⟨b,hb⟩ := e k
  exact ⟨a*b,by rw [← mul_assoc,ha,hb,Int.cast_mul]⟩

lemma integerAdmit {B : Block ι n} {M : ℕ} (ha : integralSeq M B.a) (hw : integralSeq M B.w)
    (hb : ∀ k, ∃ z : ℤ, B.b k = z) (hj : ∀ i, ∃ z : ℤ, B.j i = z)
    (hf : ∀ k i, ∃ z : ℤ, B.f k i = z) :
    Admits B (integralSeq M) := by
  refine ⟨?_,?_,ha,hw,fun h => mulSeq h hb,
    fun i _ h => mulSeq h (fun _ => hj i),fun i _ h => mulSeq h (fun k => hf k i)⟩
  · intro x y a b i; obtain ⟨u,hu⟩ := a i; obtain ⟨v,hv⟩ := b i
    exact ⟨u+v,by rw [mul_add,hu,hv,Int.cast_add]⟩
  intro x y a b i; obtain ⟨u,hu⟩ := a i; obtain ⟨v,hv⟩ := b i
  exact ⟨u-v,by rw [mul_sub,hu,hv,Int.cast_sub]⟩

def expansion (T : Ten ι) (d : ℕ) :=
  ∃ v : ι → ι → ℤ, ∀ y z i, T y z i = ∑ j, ((2:ℝ)^d)⁻¹*v j i*v j y*v j z

set_option maxHeartbeats 800000 in
theorem factorialBlocks {T : Ten ι} (t : expansion T d) (dim : Fintype.card ι = l*(n+2)) :
    ∃ V : Fin l → Block ι n, matchesTarget V T ∧ cleared V (2^d * n.factorial) := by
  obtain ⟨v,tv⟩ := t
  let e : (Fin l × Option (Fin (n+1))) ≃ ι := Fintype.equivOfCardEq (by simp [dim])
  obtain ⟨w,hw⟩ := rationalWeights n (((2:ℚ)^d)⁻¹)
  simp only [nodes,Rat.cast_natCast,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat] at hw
  let V : Fin l → Block ι n := fun j =>
    ⟨fun i => v (e (j,none)) i,fun k i => v (e (j,some k)) i,
      fun _ => ((2:ℂ)^d)⁻¹,((2:ℂ)^d)⁻¹,fun k => k.val,fun k => w k,hw⟩
  have ok (j) : Admits (V j) (integralSeq (2^d*n.factorial)) := by
    apply integerAdmit
    · intro i
      exact ⟨n.factorial,by simp [V];field_simp⟩
    · intro i; obtain ⟨z,hz⟩ := integralWeight (d:=d) (w:=fun k => (w k:ℂ)) hw i
      exact ⟨z,by simpa [V] using hz⟩
    · intro i; exact ⟨i.val,by simp [V]⟩
    · exact fun i => ⟨_,rfl⟩
    exact fun i j => ⟨_,rfl⟩
  refine ⟨V,?_,?_⟩
  · intro y z i
    rw [tv,← e.sum_comp,Fintype.sum_prod_type]
    simp [Fintype.sum_option,Block.target,V,cubeC,mul_assoc]
  intro u y z i
  have h (j : Fin l) (k : Fin (n+1)) := allAdmit (ok j) u y z i k
  choose a ha using h
  refine ⟨∑ j,∑ k, a j k,?_⟩
  unfold coeffSet together
  simp only [mul_sum,ha,Int.cast_sum]
end WalshScale
end Saving
end

/-! ## Moving powers of two into the grid exponent -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
namespace WalshScale
variable {n l d s q : ℕ} {β : Type} [Fintype β]

theorem shiftedGrid (hn : 2 ≤ n) (hq : 6+5*s ≤ q) :
    let t := value n (q+s)
    s+2*stepGrid n (q+s) ≤ q ∧ 1 ≤ t ∧ rootScale n q ≤ t ∧ t ≤ 2^(s+1)*rootScale n q ∧
    ∃ u v : ℕ, (u:ℝ) ≤ 2^n ∧ t^(n+1) = 2^q*2^s*(u:ℝ) ∧ (2:ℝ)^q = 2^s*t^2*(v:ℝ) := by
  let k := stepGrid n (q+s)
  obtain ⟨a,b,_⟩ := gridBounds (n:=n) (q:=q+s) (by omega) (by omega)
  have bound : s+2*k ≤ q := by
    have t := Nat.mul_le_mul (show 3 ≤ n+1 by omega) (show k-1 ≤ k-1 by omega)
    rw [Nat.mul_sub (n+1),Nat.mul_one,mul_comm (n+1)] at t
    change k*(n+1) ≤ _ at b
    omega
  obtain ⟨ht,lo,hi,u,_,e,_⟩ := gridReal (n:=n) (q:=q+s) (by omega) (by omega)
  have hp := scaleOne n q
  rw [pow_add (2:ℝ) q s] at e hi lo
  have he : (2:ℝ)^q*2^s > 0 := by positivity
  refine ⟨bound,ht,?_,?_,u,2^(q-(s+2*k)),?_,e,?_⟩
  · apply le_of_pow_le_pow_left₀ (n:=n+1) (by omega) (by linarith)
    rw [scaleEq]; exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans lo
  · apply le_of_pow_le_pow_left₀ (n:=n+1) (by omega) (mul_nonneg (by positivity) (by linarith))
    rw [mul_pow,scaleEq,mul_comm _ ((2:ℝ)^q),← pow_mul]
    apply hi.trans
    rw [mul_assoc,← pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith
  · exact le_of_mul_le_mul_left (e.symm.trans_le hi) he
  push_cast
  change (2:ℝ)^q = 2^s*(2^k)^2*2^(q-(s+2*k))
  rw [← pow_mul,mul_comm k,← pow_add,← pow_add,Nat.add_sub_of_le bound]

def shifted (T : Ten ι) (m n s : ℕ) :=
  ∃ C ≥ (1:ℝ), ∀ q ≥ 6+5*s, ∃ A B E : Ten ι, CP (liftC A) m ∧ sym A ∧
    model T A B E (2^q) ∧ integerRows B ∧ integerRows ((2:ℝ)^q • A) ∧
    integerRows ((2:ℝ)^(s+2*stepGrid n (q+s)) • A) ∧
    bound B (C*rootScale n q) ∧ bound E (C/rootScale n q)

set_option maxHeartbeats 1500000 in
theorem oddScale {T : Ten ι} {V : β → Block ι n} {L : ℕ} (hn : 2 ≤ n)
    (it : integerRows T) (mt : matchesTarget V T) (h : cleared V (2^s*L)) :
    shifted ((L:ℝ) • T) (Fintype.card β*(n+1)) n s := by
  obtain ⟨F,c,hc,bf,if',eq⟩ := realize h
  let K := (2:ℝ)^n*(2*c)*2^(s+1)
  have cp : 0 < c := by linarith
  have ps : 1 ≤ (2:ℝ)^s := one_le_pow₀ (by norm_num)
  have hk : 2*c ≤ K := by
    exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  refine ⟨K,by linarith,?_⟩
  intro q hq
  let t := value n (q+s)
  let Q : ℝ := 2^q
  let p := (2:ℝ)^s
  let u' := p⁻¹
  obtain ⟨_,ht,lo,up,u,v,hu,e,g⟩ := shiftedGrid hn hq
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have pp : 0 < p := by unfold p; positivity
  have sx := scaleOne n q
  have xp : 0 < rootScale n q := by linarith
  let E := (u'/t^2) • (F .l0 + t • F .l1)
  let B := (u'*(p*u)) • (F .h0 + t • F .h1)
  let T' := (L:ℝ) • T
  let A := T'+E+Q • B
  have a : model T' A B E Q := fun _ _ => rfl
  have b : u'*(p*u) = (u:ℝ) := inv_mul_cancel_left₀ pp.ne' _
  have y : u'*((2^s*L:ℕ):ℝ) = (L:ℝ) := by push_cast; exact inv_mul_cancel_left₀ pp.ne' _
  obtain ⟨r,sa⟩ := buildUpper (M:=2^s*L) (s:=u') mt eq tp
    (u:=p*u) (Q:=Q) (e.trans (mul_assoc _ _ _)) A (by rw [y])
  have iT : integerRows T' := fun i j k => whole_mul (natWhole _) (it i j k)
  have tInt : whole t := powWhole _
  have iB : integerRows B := sumGrid (by rw [b];exact natWhole _) tInt (if' _) (if' _)
  have pq : (2:ℝ)^(s+2*stepGrid n (q+s)) = p*t^2 := by
    unfold p t value; rw [pow_add,mul_comm 2,pow_mul]
  have ie : integerRows ((2:ℝ)^(s+2*stepGrid n (q+s)) • E) := by
    unfold E
    rw [pq,smul_smul,show p*t^2*(u'/t^2)=1 by unfold u';field_simp]
    exact sumGrid ⟨1,by simp⟩ tInt (if' _) (if' _)
  have iA := gridInt iT iB a (powWhole _) (powWhole _) ie
  refine ⟨A,B,E,r,sa,a,iB,?_,iA,?_,?_⟩
  · rw [pq] at iA
    rw [g,mul_comm _ (v:ℝ),mul_smul]
    exact fun i j k => whole_mul (natWhole v) (iA i j k)
  · unfold B; rw [b]
    apply boundUp (sumBound (by positivity : 0 ≤ (u:ℝ)) ht cp.le (bf .h0) (bf .h1))
    calc
      _ ≤ (2:ℝ)^n*(2*c*(2^(s+1)*rootScale n q)) := by gcongr
      _ = K*rootScale n q := by unfold K;ring
  unfold E u'
  apply boundUp (sumBound (by positivity : 0 ≤ p⁻¹/t^2) ht cp.le (bf .l0) (bf .l1))
  change p⁻¹/t^2*(2*c*t) ≤ K/rootScale n q
  calc
    _ = (2*c)/(p*t) := by field_simp
    _ ≤ _ := div_le_div₀ (by linarith) hk xp (lo.trans (le_mul_of_one_le_left tp.le ps))

/-- Integral character expansions with power-of-two denominator. The power of
two removed from the factorial can be absorbed into the grid shift. -/
theorem attainOdd {T : Ten ι} (hn : 2 ≤ n) (it : integerRows T) (t : expansion T d)
    (dim : Fintype.card ι = l*(n+2)) :
    ∃ s L : ℕ, Odd L ∧ n.factorial = 2^s * L ∧
      shifted ((L:ℝ) • T) (l*(n+1)) n (d+s) := by
  obtain ⟨s,L,o,e⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.factorial_pos n).ne'
  obtain ⟨V,b,h⟩ := factorialBlocks t dim
  rw [e,← mul_assoc,← pow_add] at h
  exact ⟨s,L,o,e,by simpa using oddScale hn it b h⟩
end WalshScale
end Saving
end

/-! ## The XOR tensor for any bit count -/
noncomputable section
open Matrix Finset Module
open scoped BigOperators
namespace Saving
variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false
namespace WalshScale
variable {n l d : ℕ}
abbrev Bits (d : ℕ) := Fin d → Bool
def xorTable (d : ℕ) : Ten (Bits d) := fun y z i =>
  if (fun k => Bool.xor (i k) (y k)) = z then 1 else 0
def signBit (a x : Bool) : ℤ := if a && x then -1 else 1
def walsh (a x : Bits d) : ℤ := ∏ i, signBit (a i) (x i)

lemma walshSum (y z i : Bits d) :
    ∑ a, walsh a i * walsh a y * walsh a z =
    if (fun k => Bool.xor (i k) (y k)) = z then (2:ℤ)^d else 0 := by
  have e (i y z : Bool) : (∑ a, signBit a i * signBit a y * signBit a z) =
      (if Bool.xor i y = z then (2:ℤ) else 0) := by
    cases i <;> cases y <;> cases z <;> simp [signBit]
  simp only [walsh,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k a => signBit a (i k)*signBit a (y k)*signBit a (z k))]
  simp only [e]
  split
  next eq =>
    have h (k) := congrFun eq k
    simp [h]
  next ne =>
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ne
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

lemma xorExpansion (d : ℕ) : expansion (xorTable d) d := by
  refine ⟨walsh,?_⟩
  intro y z i
  have g := congrArg (fun a : ℤ => (a:ℝ)) (walshSum y z i)
  simp only [Int.cast_sum,Int.cast_mul,mul_assoc] at g
  simp only [mul_assoc,← mul_sum,g,xorTable]
  split <;> simp

lemma xorInt (d : ℕ) : integerRows (xorTable d) := by
  intro y z i; unfold xorTable; split
  · exact ⟨1,by simp⟩
  exact ⟨0,by simp⟩

lemma xorDiagonal (d : ℕ) : rationalDiag (xorTable d) := by
  let W : Matrix (Bits d) (Bits d) ℚ := Matrix.of fun i j => (walsh i j:ℚ)
  have eq : Wᵀ * W = (2:ℚ)^d • (1 : Matrix (Bits d) (Bits d) ℚ) := by
    apply Matrix.ext; intro i j
    let o : Bits d := fun _ => false
    have h (k : Bits d) : walsh k o = 1 := by simp [walsh,o,signBit]
    have e := congrArg (fun a : ℤ => (a:ℚ)) (walshSum o j i)
    by_cases he : i=j <;> simpa [Matrix.mul_apply,W,h,mul_one,o,he,one_apply] using e
  have v := congrArg Matrix.det eq
  rw [det_mul,det_transpose,det_smul,det_one] at v
  refine ⟨W,fun _ => ((2:ℚ)^d)⁻¹,?_,by intro; positivity,?_⟩
  · intro z; rw [z,zero_mul] at v; exact (by positivity : 0 < ((2:ℚ)^d)^Fintype.card (Bits d)*1).ne v
  intro y z i
  have g := congrArg (fun a : ℤ => (a:ℝ)) (walshSum y z i)
  simp only [Int.cast_sum,Int.cast_mul,mul_assoc] at g
  simp only [W,of_apply,Rat.cast_intCast,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat,
    mul_assoc,← mul_sum,g,xorTable]
  split <;> simp

/-- Arbitrary bit count, block size and multiplicity. The factor L is exactly
the odd part of n!, with r=n+1. Lower bounds include the unscaled XOR tensor. -/
theorem xorSharp (hn : 2 ≤ n) (hl : 1 ≤ l) (dim : 2^d = l*(n+2)) :
    heightLaw (xorTable d) (l*(n+1)) n ∧ precisionLaw (xorTable d) (l*(n+1)) n ∧
    ∃ s L : ℕ, Odd L ∧ n.factorial = 2^s*L ∧
      shifted ((L:ℝ) • xorTable d) (l*(n+1)) n (d+s) ∧
      heightLaw ((L:ℝ) • xorTable d) (l*(n+1)) n ∧
      precisionLaw ((L:ℝ) • xorTable d) (l*(n+1)) n := by
  have eq : Fintype.card (Bits d) = l*(n+2) := by simp [Bits,dim]
  obtain ⟨s,L,o,e,h⟩ := attainOdd hn (xorInt d) (xorExpansion d) eq
  have a := xorDiagonal d
  have p : 0 < L := by obtain ⟨k,r⟩ := o; omega
  have b := rationalScale a p
  exact ⟨heightSharp (diagRegular (rationalComplex a)) hl eq,precisionSharp a hl eq,s,L,o,e,h,
    heightSharp (diagRegular (rationalComplex b)) hl eq,precisionSharp b hl eq⟩
end WalshScale
end Saving
end

#print axioms Saving.WalshScale.integralWeight
#print axioms Saving.WalshScale.factorialBlocks
#print axioms Saving.WalshScale.shiftedGrid
#print axioms Saving.WalshScale.oddScale
#print axioms Saving.WalshScale.attainOdd
#print axioms Saving.WalshScale.xorSharp
