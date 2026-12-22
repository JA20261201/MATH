import RankSavingScale

/-! Weighted interpolation on the consecutive integer nodes 0,...,n.
If n! = 2^s K³ M, the target scale K² M suffices, including for multiple blocks.
The two terms containing three copies of the distinguished vector must be
summed before clearing denominators. -/
noncomputable section
open Finset
namespace Saving.WalshScale

variable {n l d s K M : ℕ}

/-- All moments of the weights with integral leading moment are integers. Multiplying the
weights by x - (n+1) drops the last node and reduces the order by one. -/
theorem integralMoments {a₀ : ℤ} {w : Fin (n+1) → ℂ}
    (mom : ∀ k ≤ n, ∑ i, w i * (i.val:ℂ)^k = if k=n then (a₀:ℂ) else 0) (m : ℕ) :
    ∃ z : ℤ, ∑ i, w i * (i.val:ℂ)^m = z := by
  induction n generalizing m with
  | zero =>
    have h : w 0 = a₀ := by simpa using mom 0 le_rfl
    exact ⟨a₀*(0:ℤ)^m,by simp [h]⟩
  | succ n ih =>
    let a := ((n+1:ℕ):ℂ)
    let v := fun i : Fin (n+1) => w i.castSucc * ((i.val:ℂ)-a)
    have diff (k : ℕ) : ∑ i, v i * (i.val:ℂ)^k =
        (∑ i, w i * (i.val:ℂ)^(k+1)) - a * ∑ i, w i * (i.val:ℂ)^k := by
      rw [mul_sum,← sum_sub_distrib]
      conv_rhs => rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last,Fin.val_castSucc, v,a,pow_succ]
      have hz : w (Fin.last (n+1))*(a^k*a) - a*(w (Fin.last (n+1))*a^k) = 0 := by ring
      rw [hz,add_zero]
      apply sum_congr rfl
      intro i _
      ring
    have mv : ∀ k ≤ n, ∑ i, v i * (i.val:ℂ)^k = if k=n then (a₀:ℂ) else 0 := by
      intro k hk
      rw [diff,mom (k+1) (by omega),mom k (by omega)]
      simp [show k ≠ n+1 by omega]
    induction m with
    | zero => exact ⟨0,by rw [mom 0 (by omega)]; simp⟩
    | succ m prev =>
      obtain ⟨x,hx⟩ := ih mv m
      obtain ⟨y,hy⟩ := prev
      refine ⟨x+(n+1:ℕ)*y,?_⟩
      rw [diff] at hx
      push_cast
      rw [← hx,← hy]
      unfold a; push_cast; ring

variable {ι : Type}

private def pureMoment (t : Term) (n : ℕ) (b : ℂ) : ℂ :=
  match t with
  | .l0 => b^(n+2)
  | .l1 => b^(n+1)
  | .h0 | .h1 => 0

set_option maxHeartbeats 900000 in
/-- Clear one summand, subtracting only the pure distinguished-vector term.
Here the other vectors are multiples of K, and the two output coefficients
are correspondingly rescaled. -/
private lemma clearMixed (B : Block ι n) (S : ℕ) (k : Fin (n+1))
    (hb : ∃ b : ℤ, B.b k = b) (hj : ∀ i, ∃ a : ℤ, B.j i = a)
    (hf : ∀ i, ∃ a : ℤ, B.f k i = (K:ℂ)*a)
    (ha : ∀ i, ∃ a : ℤ, (S:ℂ)*B.a k*B.f k i = a)
    (hw : ∃ w : ℤ, (S:ℂ)*B.w k*K = w) (t : Term) (y z i : ι) :
    ∃ c : ℤ, (S:ℂ)*piece t B k y z i -
      (S:ℂ)*B.w k*pureMoment t n (B.b k)*cubeC B.j y z i = c := by
  obtain ⟨b,eb⟩ := hb
  obtain ⟨u,eu⟩ := hj i; obtain ⟨v,ev⟩ := hj y; obtain ⟨r,er⟩ := hj z
  obtain ⟨x,ex⟩ := hf i; obtain ⟨y',ey⟩ := hf y
  obtain ⟨a,ea⟩ := ha z; obtain ⟨w,ew⟩ := hw
  cases t with
  | l0 =>
    refine ⟨(u-b*K*x)*(v-b*K*y')*a + w*b^(n+2)*r*(b^2*K*x*y'-b*(u*y'+x*v)),?_⟩
    simp only [piece,Block.l0,cubeC,pureMoment,eu,ev,er,ex,ey,eb]
    push_cast
    rw [← ea,← ew]; ring
  | l1 =>
    refine ⟨(u*K*y'+K*x*v-2*b*K^2*x*y')*a - w*r*K*x*y'*b^(n+3),?_⟩
    simp only [piece,Block.l1,cubeC,pureMoment,eu,ev,er,ex,ey,eb]
    push_cast
    rw [← ea,← ew]; ring
  | h0 =>
    refine ⟨w*r*(u*y'+x*v-b*K*x*y'),?_⟩
    simp only [piece,Block.h0,pureMoment,eu,ev,er,ex,ey,eb]
    push_cast
    rw [← ew]; ring
  | h1 =>
    refine ⟨w*r*K*x*y',?_⟩
    simp only [piece,Block.h1,pureMoment,er,ex,ey]
    push_cast
    rw [← ew]; ring

/-- Denominator criterion for one block at consecutive nodes. The factor K is
only needed in terms with at least one non-distinguished input vector. -/
theorem clearBlock {B : Block ι n} {K S : ℕ}
    (hb : ∀ k, B.b k = k.val) (hj : ∀ i, ∃ a : ℤ, B.j i = a)
    (hf : ∀ k i, ∃ a : ℤ, B.f k i = (K:ℂ)*a)
    (ha : ∀ k i, ∃ a : ℤ, (S:ℂ)*B.a k*B.f k i = a)
    (hw : ∀ k, ∃ w : ℤ, (S:ℂ)*B.w k*K = w)
    (hd : ∃ a : ℤ, (S:ℂ)*B.d = a) (t : Term) (y z i : ι) :
    ∃ c : ℤ, (S:ℂ)*(∑ k, piece t B k y z i) = c := by
  obtain ⟨a,ea⟩ := hd
  have mom (m : ℕ) (hm : m ≤ n) :
      ∑ k, (S:ℂ)*B.w k*(k.val:ℂ)^m = if m=n then (a:ℂ) else 0 := by
    simp only [mul_assoc,← mul_sum,← hb,B.moments _ hm]
    split <;> simp [ea]
  have pure : ∃ r : ℤ, ∑ k, (S:ℂ)*B.w k*pureMoment t n (B.b k) = r := by
    simp only [hb]
    cases t with
    | l0 => exact integralMoments mom (n+2)
    | l1 => exact integralMoments mom (n+1)
    | h0 | h1 => exact ⟨0,by simp [pureMoment]⟩
  obtain ⟨r,er⟩ := pure
  obtain ⟨u,eu⟩ := hj i; obtain ⟨v,ev⟩ := hj y; obtain ⟨q,eq⟩ := hj z
  choose g eg using fun k => clearMixed B S k ⟨k.val,by simp [hb]⟩ hj
    (hf k) (ha k) (hw k) t y z i
  have e := sum_congr (s₁:=univ) rfl (fun k _ => eg k)
  rw [sum_sub_distrib,← mul_sum,← sum_mul,er] at e
  refine ⟨(∑ k, g k)+r*(u*v*q),?_⟩
  rw [sub_eq_iff_eq_add.mp e]
  simp [cubeC,eu,ev,eq]

variable [Fintype ι]

set_option maxHeartbeats 800000 in
/-- Scaling the non-distinguished vectors by K and dividing their cubic
coefficients by K³ preserves the target. Equivalently, divide each input
by K and multiply its output by K² to obtain the input weight 1/K. -/
theorem weightedBlocks {T : Ten ι} (t : expansion T d)
    (dim : Fintype.card ι = l*(n+2)) (fac : n.factorial = 2^s*(K^3*M)) :
    ∃ V : Fin l → Block ι n, matchesTarget V T ∧ cleared V (2^(d+s)*(K^2*M)) := by
  have hk : K ≠ 0 := by
    intro h
    exact (Nat.factorial_pos n).ne' (by simpa [h] using fac)
  obtain ⟨v,tv⟩ := t
  let e : (Fin l × Option (Fin (n+1))) ≃ ι := Fintype.equivOfCardEq (by simp [dim])
  obtain ⟨w,hw⟩ := rationalWeights n (((2:ℚ)^d)⁻¹)
  simp only [nodes,Rat.cast_natCast,Rat.cast_inv,Rat.cast_pow,Rat.cast_ofNat] at hw
  let a := ((2:ℂ)^d)⁻¹/(K:ℂ)^3
  let S := 2^(d+s)*(K^2*M)
  let V : Fin l → Block ι n := fun j =>
    ⟨fun i => v (e (j,none)) i,fun k i => (K:ℂ)*v (e (j,some k)) i,
      fun _ => a,((2:ℂ)^d)⁻¹,fun k => k.val,fun k => w k,hw⟩
  have ak : (S:ℂ)*a*K = 2^s*M := by
    unfold S a; push_cast; rw [pow_add]; field_simp
  have sk : (S:ℂ)*K = (2:ℂ)^d*n.factorial := by
    unfold S; rw [fac]; push_cast; rw [pow_add]; ring
  have aw (k : Fin (n+1)) : ∃ z : ℤ, (S:ℂ)*(w k:ℂ)*K = z := by
    rw [mul_right_comm,sk]
    exact integralWeight (d:=d) (w:=fun k => (w k:ℂ)) hw k
  have ad : ∃ z : ℤ, (S:ℂ)*((2:ℂ)^d)⁻¹ = z := by
    refine ⟨(2^s*(K^2*M):ℕ),?_⟩
    unfold S; push_cast; rw [pow_add]; field_simp
  have af (j k i) : ∃ z : ℤ, (S:ℂ)*(V j).a k*(V j).f k i = z := by
    refine ⟨(2:ℤ)^s*M*v (e (j,some k)) i,?_⟩
    simp only [V,← mul_assoc,ak]
    push_cast; rfl
  refine ⟨V,?_,?_⟩
  · intro y z i
    rw [tv,← e.sum_comp,Fintype.sum_prod_type]
    simp only [Fintype.sum_option,Block.target,V,cubeC,Complex.ofReal_sum,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,
      Complex.ofReal_ofNat,Complex.ofReal_intCast]
    apply sum_congr rfl; intro j _
    congr 1
    · ring
    apply sum_congr rfl; intro k _
    unfold a; field_simp
  intro u y z i
  have h (j : Fin l) := clearBlock (B:=V j) (K:=K) (S:=S) (fun _ => rfl)
    (fun _ => ⟨_,rfl⟩) (fun _ _ => ⟨_,rfl⟩) (af j) aw ad u y z i
  choose c hc using h
  refine ⟨∑ j,c j,?_⟩
  unfold coeffSet together
  rw [mul_sum,Int.cast_sum]
  exact sum_congr rfl (fun j _ => hc j)

/-- For an integral expansion, every cube K³ dividing the odd part N of n!
gives a construction at scale N/K. No maximality assumption on K is needed. -/
theorem weightedScale {T : Ten ι} {N : ℕ} (hn : 2 ≤ n) (it : integerRows T)
    (t : expansion T d) (dim : Fintype.card ι = l*(n+2))
    (fac : n.factorial = 2^s*N) (h : K^3 ∣ N) :
    shifted (((N/K:ℕ):ℝ) • T) (l*(n+1)) n (d+s) := by
  classical
  obtain ⟨M,rfl⟩ := h
  have hk : 0 < K := Nat.pos_of_ne_zero (by
    intro h
    exact (Nat.factorial_pos n).ne' (by simpa [h] using fac))
  obtain ⟨V,mt,c⟩ := weightedBlocks t dim fac
  rw [show K^3*M/K = K^2*M by rw [pow_succ',mul_assoc,Nat.mul_div_cancel_left _ hk]]
  simpa using oddScale hn it mt c

/-- The weighted construction and matching height and precision laws
for an arbitrary number of bits and any compatible number of blocks. -/
theorem weightedXor {N : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ l) (dim : 2^d = l*(n+2))
    (fac : n.factorial = 2^s*N) (h : K^3 ∣ N) :
    let T := ((N/K:ℕ):ℝ) • xorTable d
    shifted T (l*(n+1)) n (d+s) ∧ heightLaw T (l*(n+1)) n ∧
      precisionLaw T (l*(n+1)) n := by
  have eq : Fintype.card (Bits d) = l*(n+2) := by simp [Bits,dim]
  have hp : N ≠ 0 := by
    intro e
    exact (Nat.factorial_pos n).ne' (by simpa [e] using fac)
  have hk : K ∣ N := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans h
  have pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hp) hk)
    (Nat.pos_of_dvd_of_pos hk (Nat.pos_of_ne_zero hp))
  have diag := rationalScale (xorDiagonal d) pos
  exact ⟨weightedScale hn (xorInt d) (xorExpansion d) eq fac h,
    heightSharp (diagRegular (rationalComplex diag)) hl eq,precisionSharp diag hl eq⟩

end Saving.WalshScale
end

#print axioms Saving.WalshScale.integralMoments
#print axioms Saving.WalshScale.clearBlock
#print axioms Saving.WalshScale.weightedBlocks
#print axioms Saving.WalshScale.weightedScale
#print axioms Saving.WalshScale.weightedXor
