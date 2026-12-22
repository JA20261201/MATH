import RankSavingXor

/-! Independent input weights. Only the two mixed projections of the high
part are specified. The output perturbation and the pure high coefficient
are arbitrary. All assumptions apply at one precision. -/
noncomputable section
open Matrix Finset RankSaving
namespace Saving.Template
variable {ι : Type} [Fintype ι] {xs : List ℚ} {d : ℕ}

namespace Walsh
variable (w : Walsh ι xs d)

def weightedRaw (t : ℕ) (c e g : ℚ → ℝ) : Ten ι :=
  ∑ b ∈ xs.toFinset, box (((t:ℝ)-b) • w.f b + c b • w.j)
    (((t:ℝ)-b) • w.f b + e b • w.j) (w.f b + g b • w.j)

def weightedHigh (u v h : ℚ → ℝ) : Ten ι :=
  ∑ b ∈ xs.toFinset,
    (u b • box (w.f b) w.j w.j + v b • box w.j (w.f b) w.j +
     h b • box (w.f b) (w.f b) w.j)

lemma diagonal (t : ℕ) (c e g : ℚ → ℝ) {b : ℚ} (hb : b ∈ xs) :
    proj (w.f b) (w.f b) (w.f b) (w.weightedRaw t c e g) =
      ((t:ℝ)-b)^2 * ((2:ℝ)^d)^3 := by
  unfold weightedRaw
  rw [map_sum, sum_eq_single_of_mem b (List.mem_toFinset.mpr hb)]
  · simp [boxProj,dotProduct_add,dotProduct_smul,w.fj b hb,w.ff b hb b hb];ring
  intro a ha ne
  simp [boxProj,dotProduct_add,dotProduct_smul,w.fj b hb,
    w.ff b hb a (List.mem_toFinset.mp ha),ne]

lemma centre (t : ℕ) (c e g : ℚ → ℝ) {b : ℚ} (hb : b ∈ xs) :
    proj w.j w.j (w.f b) (w.weightedRaw t c e g) = c b * e b * ((2:ℝ)^d)^3 := by
  unfold weightedRaw
  rw [map_sum, sum_eq_single_of_mem b (List.mem_toFinset.mpr hb)]
  · simp [boxProj,dotProduct_add,dotProduct_smul,w.fj b hb,w.ff b hb b hb,
      dotProduct_comm w.j (w.f b),w.jj];ring
  intro a ha ne
  simp [boxProj,dotProduct_add,dotProduct_smul,w.fj b hb,
    w.ff b hb a (List.mem_toFinset.mp ha),ne]

lemma mixedLeft (u v h : ℚ → ℝ) {b : ℚ} (hb : b ∈ xs) :
    proj (w.f b) w.j w.j (w.weightedHigh u v h) = u b * ((2:ℝ)^d)^3 := by
  unfold weightedHigh
  rw [map_sum, sum_eq_single_of_mem b (List.mem_toFinset.mpr hb)]
  · simp [boxProj,w.fj b hb,w.ff b hb b hb,dotProduct_comm w.j (w.f b),w.jj];ring_nf;simp
  intro a ha ne
  simp [boxProj,w.fj b hb,w.ff b hb a (List.mem_toFinset.mp ha),ne]

lemma mixedRight (u v h : ℚ → ℝ) {b : ℚ} (hb : b ∈ xs) :
    proj w.j (w.f b) w.j (w.weightedHigh u v h) = v b * ((2:ℝ)^d)^3 := by
  unfold weightedHigh
  rw [map_sum, sum_eq_single_of_mem b (List.mem_toFinset.mpr hb)]
  · simp [boxProj,w.fj b hb,w.ff b hb b hb,dotProduct_comm w.j (w.f b),w.jj];ring_nf;simp
  intro a ha ne
  simp [boxProj,w.fj b hb,w.ff b hb a (List.mem_toFinset.mp ha),ne]

end Walsh

/-- A real dyadic scalar, without choosing a rational representation. -/
def dyReal (x : ℝ) : Prop := ∃ k : ℕ, whole ((2:ℝ)^k * x)

lemma dyReal.mul {x y : ℝ} (hx : dyReal x) (hy : dyReal y) : dyReal (x*y) := by
  obtain ⟨k,h⟩ := hx
  obtain ⟨l,j⟩ := hy
  exact ⟨k+l,by rw [pow_add,mul_mul_mul_comm]; exact whole_mul h j⟩

lemma dyReal.rat {x : ℚ} (h : dyReal (x:ℝ)) : dyadic x := by
  obtain ⟨k,z,e⟩ := h
  exact ⟨k,z,by exact_mod_cast e⟩

lemma dyProjection {A V : Ten ι} {a b c : Vec ι}
    (ia : integral a) (ib : integral b) (ic : integral c)
    {q k m : ℕ} {L : ℤ} {x : ℝ}
    (grid : integerRows ((2:ℝ)^q • A))
    (scale : (2:ℝ)^k • A = ((L:ℝ) * (2:ℝ)^m) • V)
    (projV : proj a b c V = x * ((2:ℝ)^d)^3) :
    dyReal ((L:ℝ)*x) := by
  obtain ⟨z,hz⟩ := projWhole ia ib ic grid
  have h := congrArg (proj a b c) scale
  rw [map_smul,smul_eq_mul] at hz
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,projV] at h
  refine ⟨q+m+d*3,2^k*z,?_⟩
  push_cast
  rw [pow_add,pow_add,pow_mul,← hz]
  linear_combination -(2:ℝ)^q * h

/-- The grid and integer correction force a square constraint on every
node and on every interpolation weight, even with real input coefficients. -/
theorem weightedGrid (w : Walsh ι xs d) {A B : Ten ι} {q k m s t : ℕ} {L : ℤ}
    {c e g u v h : ℚ → ℝ}
    (matchWeights : ∀ b ∈ xs, c b * e b * u b * v b = (weight xs b:ℝ)^2)
    (low : (2:ℝ)^k • A = (L:ℝ) • w.weightedRaw t c e g)
    (high : (2:ℝ)^m • B = ((L:ℝ)*(2:ℝ)^s) • w.weightedHigh u v h)
    (grid : integerRows ((2:ℝ)^q • A)) (ib : integerRows B) (b : ℚ) (hb : b ∈ xs) :
    dyadic ((L:ℚ)*((t:ℚ)-b)^2) ∧ dyadic ((L:ℚ)^3*(weight xs b)^2) := by
  have hl : (2:ℝ)^k • A = ((L:ℝ)*(2:ℝ)^0) • w.weightedRaw t c e g := by simpa using low
  have ii : integerRows ((2:ℝ)^0 • B) := by simpa using ib
  have fi := w.if' b hb
  have a := dyProjection fi fi fi grid hl (w.diagonal t c e g hb)
  have i := dyProjection w.ij w.ij fi grid hl (w.centre t c e g hb)
  have l := dyProjection fi w.ij w.ij ii high (w.mixedLeft u v h hb)
  have r := dyProjection w.ij fi w.ij ii high (w.mixedRight u v h hb)
  constructor
  · apply dyReal.rat
    push_cast
    exact a
  · apply dyReal.rat
    push_cast
    rw [← matchWeights b hb, show (L:ℝ)^3*(c b*e b*u b*v b) =
        (L*(c b*e b))*(L*u b)*(L*v b) by ring]
    exact (i.mul l).mul r
end Saving.Template
end


/-! Arithmetic obstruction for a weighted template with rational nodes. -/
open Finset RankSaving
namespace Saving.Template

variable {D p n t : ℕ} {L : ℤ} {xs : List ℚ}

/-- If the square of an odd prime does not divide L, then dyadicity of
L x² forces the reduced denominator of x to be a unit at that prime. -/
private lemma denominatorUnit (hp : p.Prime) (odd : Odd p) (hL : ¬ p^2 ∣ L.natAbs)
    {x : ℚ} (h : dyadic (L * x^2)) : p.Coprime x.den := by
  obtain ⟨k,z,hz⟩ := h
  have hn : L ≠ 0 := by intro e; simp [e] at hL
  have e : Rat.divInt z (2^k*L) = x^2 := by
    rw [Rat.divInt_eq_div, div_eq_iff (by exact_mod_cast (by positivity : (2:ℤ)^k*L ≠ 0))]
    push_cast
    rw [← hz]; ring
  have dvd := Rat.den_dvd z (2^k*L)
  rw [e, Rat.den_pow, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow] at dvd
  apply hp.coprime_iff_not_dvd.mpr
  intro hx
  exact hL (((Nat.coprime_two_right.mpr odd).pow_right k |>.pow_left 2).dvd_of_dvd_mul_left
    ((pow_dvd_pow_of_dvd hx 2).trans dvd))

/-- A step invertible modulo D gives the same factorial divisibility as step 1. -/
private lemma unitProgression (hd : D ∣ n.factorial) {m : ℕ} (hm : D.Coprime m) (z : ℤ) :
    (D:ℤ) ∣ ∏ i ∈ range n, (z+m*(i:ℤ)) := by
  have : NeZero D := ⟨(Nat.pos_of_dvd_of_pos hd (Nat.factorial_pos _)).ne'⟩
  let u := ZMod.unitOfCoprime m hm.symm
  let a := ((↑u⁻¹ : ZMod D)*z).val
  have e : (u : ZMod D)*a = (z:ZMod D) := by
    unfold a; rw [ZMod.natCast_zmod_val,← mul_assoc,Units.mul_inv,one_mul]
  have c : (u : ZMod D) = m := ZMod.coe_unitOfCoprime _ _
  have h := hd.trans (Nat.factorial_dvd_ascFactorial a n)
  rw [← ZMod.natCast_eq_zero_iff, Nat.ascFactorial_eq_prod_range] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h ⊢
  rw [← e,← c]
  simp only [← mul_add,prod_mul_distrib,h,mul_zero]

/-- Each summand may have a different denominator coprime to D. -/
private lemma clearSum (s : Finset ℚ) (f : ℚ → ℚ)
    (h : ∀ b ∈ s, ∃ (m : ℕ) (z : ℤ), D.Coprime m ∧ m*f b = D*z) :
    ∃ (m : ℕ) (z : ℤ), D.Coprime m ∧ m*(∑ b ∈ s, f b) = D*z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by simp⟩
  | insert i s hi ih =>
    obtain ⟨m,x,hm,ex⟩ := h i (by simp)
    obtain ⟨k,y,hk,ey⟩ := ih fun j hj => h j (by simp [hj])
    refine ⟨m*k,k*x+m*y,hm.mul_right hk,?_⟩
    rw [sum_insert hi]
    push_cast
    linear_combination (k:ℚ)*ex + (m:ℚ)*ey

/-- For every odd prime p, its contribution to the odd part of n! survives
up to exponent two, even if the nodes themselves are not dyadic. -/
theorem weightedPrime (nd : xs.Nodup) (len : xs.length = n+1)
    (nodes : ∀ b ∈ xs, dyadic ((L:ℚ)*((t:ℚ)-b)^2))
    (wt : ∀ b ∈ xs, dyadic ((L:ℚ)^3*(weight xs b)^2))
    (hp : p.Prime) (odd : Odd p) (hd : D ∣ n.factorial) (hp2 : D ∣ p^2) :
    D ∣ L.natAbs := by
  by_contra h
  have hL : ¬ p^2 ∣ L.natAbs := fun e => h (hp2.trans e)
  obtain ⟨r,z,hr,eq⟩ := clearSum (D:=D) xs.toFinset
      (fun b => L * (weight xs b * ∏ i ∈ range n, (b + (i:ℚ)))) (by
    intro b hb
    have hb' := List.mem_toFinset.mp hb
    let y := (t:ℚ)-b
    let c := (L:ℚ)*weight xs b
    have unit (x : ℚ) (hx : dyadic (L*x^2)) : D.Coprime x.den :=
      Nat.Coprime.coprime_dvd_left hp2 ((denominatorUnit hp odd hL hx).pow_left 2)
    have hy := unit y (nodes b hb')
    have hc := unit c (by
      rw [show (L:ℚ)*c^2=L^3*(weight xs b)^2 by unfold c; ring]
      exact wt b hb')
    let a := (y.den:ℤ)*t-y.num
    have ea : (a:ℚ) = y.den*b := by
      unfold a; push_cast
      rw [← Rat.den_mul_eq_num y, ← mul_sub, show (t:ℚ)-y=b by unfold y; ring]
    obtain ⟨u,hu⟩ := unitProgression hd hy a
    have ep := congrArg (fun w : ℤ => (w:ℚ)) hu
    push_cast at ep
    rw [ea] at ep
    simp only [← mul_add,prod_mul_distrib,prod_const,card_range] at ep
    refine ⟨c.den*y.den^n,c.num*u,hc.mul_right (hy.pow_right n),?_⟩
    push_cast
    rw [mul_left_comm (D:ℚ) (c.num:ℚ), ← ep, ← Rat.den_mul_eq_num c]
    unfold c; ring)
  rw [← mul_sum,rising nd len,mul_one] at eq
  have dvd : (D:ℤ) ∣ (r:ℤ)*L := ⟨z,by exact_mod_cast eq⟩
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at dvd
  exact h (hr.dvd_of_dvd_mul_left dvd)

/-- In particular, seven rational nodes force the entire odd part of 6!. -/
theorem weighted45 {xs : List ℚ} (nd : xs.Nodup) (len : xs.length = 7) {L : ℤ} {t : ℕ}
    (nodes : ∀ b ∈ xs, dyadic ((L:ℚ)*((t:ℚ)-b)^2))
    (wt : ∀ b ∈ xs, dyadic ((L:ℚ)^3*(weight xs b)^2)) : 45 ∣ L := by
  have h9 := weightedPrime (n:=6) (D:=9) (p:=3) nd len nodes wt
    (by decide) (by decide) (by decide) (by decide)
  have h5 := weightedPrime (n:=6) (D:=5) (p:=5) nd len nodes wt
    (by decide) (by decide) (by decide) (by decide)
  exact Int.natCast_dvd.mpr ((by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd h9 h5)

end Saving.Template
#print axioms Saving.Template.weightedPrime
#print axioms Saving.Template.weighted45


open Finset RankSaving
namespace Saving.Template

/-- A rational number whose square is dyadic is itself dyadic. -/
private lemma dyadicOfSquare {x : ℚ} (h : dyadic (x^2)) : dyadic x := by
  obtain ⟨k,z,hz⟩ := h
  have e : Rat.divInt z (2^k) = x^2 := by
    rw [Rat.divInt_eq_div, div_eq_iff (by positivity)]
    push_cast
    rw [← hz,mul_comm]
  have dvd := Rat.den_dvd z (2^k)
  rw [e, Rat.den_pow, Nat.cast_pow] at dvd
  obtain ⟨v,hv⟩ : (x.den:ℤ) ∣ 2^k := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans dvd
  have he := congrArg (fun w : ℤ => (w:ℚ)) hv
  push_cast at he
  refine ⟨k,v*x.num,?_⟩
  rw [Int.cast_mul,← Rat.den_mul_eq_num x,he]
  ring

/-- Dyadicity of the scaled squares also controls every cross term. -/
private lemma dyadicWeightedSum {a : ℚ} {s : Finset ℚ} {f : ℚ → ℚ}
    (h : ∀ b ∈ s, dyadic (a*(f b)^2)) : dyadic (a*(∑ b ∈ s, f b)^2) := by
  rw [pow_two,← mul_assoc,mul_sum]
  apply dySum
  intro b hb
  rw [mul_sum,sum_mul]
  apply dySum
  intro c hc
  apply dyadicOfSquare
  rw [show (a*f c*f b)^2 = (a*(f c)^2)*(a*(f b)^2) by ring]
  exact dyMul (h c hc) (h b hb)

/-- At dyadic nodes, every odd divisor D of n! satisfies D² ∣ L³
for a weighted template of length n+1. -/
theorem weightedFactorial {xs : List ℚ} {n D : ℕ} (nd : xs.Nodup) (len : xs.length = n+1)
    (hd : D ∣ n.factorial) (odd : Odd D) {L : ℤ}
    (nodes : ∀ b ∈ xs, dyadic b)
    (wt : ∀ b ∈ xs, dyadic ((L:ℚ)^3*(weight xs b)^2)) : (D:ℤ)^2 ∣ L^3 := by
  have h (b) : ∃ x, b ∈ xs → dyadic x ∧ (∏ i ∈ range n, (b+(i:ℚ))) = D*x := by
    by_cases e : b ∈ xs
    · obtain ⟨x,hx⟩ := nodeDiv hd odd (nodes b e); exact ⟨x,fun _ => hx⟩
    exact ⟨0,by simp [e]⟩
  choose x hx using h
  let f (b : ℚ) := weight xs b*x b
  have hs : D*(∑ b ∈ xs.toFinset, f b) = 1 := by
    rw [← rising nd len,mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [(hx b (List.mem_toFinset.mp hb)).2]
    unfold f; ring
  have hf (b) (hb : b ∈ xs.toFinset) : dyadic ((L:ℚ)^3*(f b)^2) := by
    have hm := List.mem_toFinset.mp hb
    have hw := (hx b hm).1
    unfold f
    rw [mul_pow,← mul_assoc,pow_two (x b)]
    exact dyMul (wt b hm) (dyMul hw hw)
  obtain ⟨k,z,hz⟩ := dyadicWeightedSum hf
  have eq : (2:ℚ)^k*L^3 = D^2*z := by
    rw [← hz,← mul_one ((2:ℚ)^k*L^3),← one_pow 2,← hs]
    ring
  have dvd : ((D^2:ℕ):ℤ) ∣ 2^k*L^3 := ⟨z,by exact_mod_cast eq⟩
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow] at dvd
  rw [← Nat.cast_pow,Int.natCast_dvd]
  exact (((Nat.coprime_two_right.mpr odd).pow_right k).pow_left 2).dvd_of_dvd_mul_left dvd

end Saving.Template
#print axioms Saving.Template.weightedFactorial

namespace Saving.Template
open RankSaving
variable {ι : Type} [Fintype ι] {xs : List ℚ} {d : ℕ}

/-- The original grid alone forces both divisibilities, with independent input weights. -/
theorem weightedObstruction (w : Walsh ι xs d) (nd : xs.Nodup) {A B : Ten ι} {q k m s t : ℕ} {L : ℤ}
    {c e g u v h : ℚ → ℝ}
    (matchWeights : ∀ b ∈ xs, c b * e b * u b * v b = (weight xs b:ℝ)^2)
    (low : (2:ℝ)^k • A = (L:ℝ) • w.weightedRaw t c e g)
    (high : (2:ℝ)^m • B = ((L:ℝ)*(2:ℝ)^s) • w.weightedHigh u v h)
    (grid : integerRows ((2:ℝ)^q • A)) (ib : integerRows B) :
    (xs.length = 7 → 45 ∣ L) ∧ (xs.length = 15 → 1576575 ∣ L) ∧
    (∀ n D : ℕ, xs.length = n+1 → D ∣ n.factorial → Odd D →
      (∀ b ∈ xs, dyadic b) → (D:ℤ)^2 ∣ L^3) := by
  have g₀ := weightedGrid w matchWeights low high grid ib
  have f := fun b hb => (g₀ b hb).1
  have g₁ := fun b hb => (g₀ b hb).2
  refine ⟨fun len => weighted45 nd len f g₁,?_,
    fun _ _ len hd odd nodes => weightedFactorial nd len hd odd nodes g₁⟩
  intro len
  have h9 := weightedPrime (n:=14) (D:=9) (p:=3) nd len f g₁
    (by decide) (by decide) (by decide) (by decide)
  have h25 := weightedPrime (n:=14) (D:=25) (p:=5) nd len f g₁
    (by decide) (by decide) (by decide) (by decide)
  have h49 := weightedPrime (n:=14) (D:=49) (p:=7) nd len f g₁
    (by decide) (by decide) (by decide) (by decide)
  have h11 := weightedPrime (n:=14) (D:=11) (p:=11) nd len f g₁
    (by decide) (by decide) (by decide) (by decide)
  have h13 := weightedPrime (n:=14) (D:=13) (p:=13) nd len f g₁
    (by decide) (by decide) (by decide) (by decide)
  have ab := (by decide : Nat.Coprime 9 25).mul_dvd_of_dvd_of_dvd h9 h25
  have abc := (by decide : Nat.Coprime 225 49).mul_dvd_of_dvd_of_dvd ab h49
  have ef := (by decide : Nat.Coprime 11 13).mul_dvd_of_dvd_of_dvd h11 h13
  exact Int.natCast_dvd.mpr ((by decide : Nat.Coprime 11025 143).mul_dvd_of_dvd_of_dvd abc ef)

end Saving.Template
#print axioms Saving.Template.weightedObstruction
