import WeightedSuffices
import RankSavingWeighted

/-! Arithmetic form of the minimum in the dyadic-node weighted template. -/
namespace Saving.WalshScale

variable {N K L : ℕ}

/-- A largest K with K³ ∣ N exists for each positive N. -/
theorem largestCubeExists (hN : 0 < N) :
    ∃ K : ℕ, K^3 ∣ N ∧ ∀ a : ℕ, a^3 ∣ N → a ≤ K := by
  let P := fun a : ℕ => a^3 ∣ N
  refine ⟨Nat.findGreatest P N, Nat.findGreatest_spec (P:=P) hN (by simp [P]),?_⟩
  intro a ha
  exact Nat.le_findGreatest (Nat.le_of_dvd hN ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans ha)) ha

/-- The largest such K is a multiple of every other candidate. -/
private lemma cubeDividesLargest (hN : 0 < N) (hk : K^3 ∣ N)
    (largest : ∀ a : ℕ, a^3 ∣ N → a ≤ K) {a : ℕ} (ha : a^3 ∣ N) : a ∣ K := by
  obtain ⟨x,y,c,ea,ek⟩ := Nat.exists_coprime a K
  let g := a.gcd K
  have gd : g^3 ∣ N := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left a K) 3).trans ha
  have hx : x^3 ∣ N/g^3 := (Nat.dvd_div_iff_mul_dvd gd).mpr (by
    rw [mul_comm,← mul_pow,show x*g = a from ea.symm]; exact ha)
  have hy : y^3 ∣ N/g^3 := (Nat.dvd_div_iff_mul_dvd gd).mpr (by
    rw [mul_comm,← mul_pow,show y*g = K from ek.symm]; exact hk)
  have h : (g*(x*y))^3 ∣ N := by
    rw [mul_pow,mul_pow,← Nat.dvd_div_iff_mul_dvd gd]
    exact ((c.pow_left 3).pow_right 3).mul_dvd_of_dvd_of_dvd hx hy
  have h₁ : K ∣ g*(x*y) := ⟨x,by calc
    g*(x*y) = (y*g)*x := by ring
    _ = K*x := by rw [show y*g = K from ek.symm]⟩
  have he : g*(x*y) = K := le_antisymm (largest _ h)
    (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans h) hN) h₁)
  refine ⟨y,?_⟩
  calc
    K = g*(x*y) := he.symm
    _ = (x*g)*y := by ring
    _ = a*y := by rw [show x*g = a from ea.symm]

/-- The square/cube obstruction is exactly divisibility by N/K. -/
theorem squareCubeIff (hN : 0 < N) (hk : K^3 ∣ N)
    (largest : ∀ a : ℕ, a^3 ∣ N → a ≤ K) :
    N^2 ∣ L^3 ↔ N/K ∣ L := by
  have hK : K ∣ N := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans hk
  constructor
  · intro h
    let g := N.gcd L
    have hg : 0 < g := Nat.gcd_pos_of_pos_left L hN
    obtain ⟨x,y,c,eN,eL⟩ := Nat.exists_coprime N L
    have hx : x^2 ∣ g := by
      apply ((c.pow_left 2).pow_right 3).dvd_of_dvd_mul_left
      apply Nat.dvd_of_mul_dvd_mul_right (show 0 < g^2 by positivity)
      rw [← mul_pow,show x*g = N from eN.symm,
        show y^3*g*g^2 = (y*g)^3 by ring,show y*g = L from eL.symm]
      exact h
    have hx3 : x^3 ∣ N := by
      rw [pow_succ',eN]
      exact mul_dvd_mul_left _ hx
    have hdiv := Nat.div_dvd_div_left hK (cubeDividesLargest hN hk largest hx3)
    have xp : 0 < x := Nat.pos_of_dvd_of_pos
      ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans hx3) hN
    rw [show N/x = g by conv_lhs => rw [eN,Nat.mul_div_cancel_left _ xp]] at hdiv
    exact hdiv.trans (Nat.gcd_dvd_right N L)
  intro h
  apply dvd_trans _ (pow_dvd_pow_of_dvd h 3)
  obtain ⟨m,em⟩ := hk
  have p := Nat.pos_of_dvd_of_pos hK hN
  refine ⟨m,?_⟩
  rw [em,show K^3*m/K = K^2*m by rw [pow_succ',mul_assoc,Nat.mul_div_cancel_left _ p]]
  ring

/-- Divisibility required of every integral realization in the prescribed
weighted Walsh template with dyadic nodes, including asymmetric inputs. -/
def requiredScale (n D : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {xs : List ℚ} {d : ℕ} (w : Template.Walsh ι xs d),
    xs.Nodup → xs.length = n+1 → (∀ b ∈ xs, Template.dyadic b) →
    ∀ {A B : Ten ι} {q k m s t : ℕ} {L : ℤ} {c e g u v h : ℚ → ℝ},
    (∀ b ∈ xs, c b * e b * u b * v b = (RankSaving.weight xs b:ℝ)^2) →
    (2:ℝ)^k • A = (L:ℝ) • w.weightedRaw t c e g →
    (2:ℝ)^m • B = ((L:ℝ)*(2:ℝ)^s) • w.weightedHigh u v h →
    integerRows ((2:ℝ)^q • A) → integerRows B → (D:ℤ) ∣ L

/-- For the largest cube divisor K³ of the odd part N of n!, the scale N/K
is forced in the dyadic-node template. It is attained by consecutive nodes
for any compatible integral expansion. The divisibility conclusion concerns
the specified template only. -/
theorem weightedMinimum {ι : Type} [Fintype ι] {n l d s : ℕ} {T : Ten ι}
    (hn : 2 ≤ n) (it : integerRows T) (t : expansion T d)
    (dim : Fintype.card ι = l*(n+2)) (fac : n.factorial = 2^s*N) (odd : Odd N) :
    ∃ K : ℕ, K^3 ∣ N ∧ (∀ a : ℕ, a^3 ∣ N → a ≤ K) ∧ 0 < N/K ∧
      requiredScale n (N/K) ∧ shifted (((N/K:ℕ):ℝ) • T) (l*(n+1)) n (d+s) := by
  have hN : 0 < N := by obtain ⟨a,ea⟩ := odd; omega
  obtain ⟨K,hk,largest⟩ := largestCubeExists hN
  have dvd : K ∣ N := (dvd_pow_self _ (by decide : 3 ≠ 0)).trans hk
  have pos := Nat.div_pos (Nat.le_of_dvd hN dvd) (Nat.pos_of_dvd_of_pos dvd hN)
  refine ⟨K,hk,largest,pos,?_,weightedScale hn it t dim fac hk⟩
  intro α _ xs d' w nd len nodes A B q k m r t' L c e g u v h coeff low high grid ib
  have hn' : N ∣ n.factorial := by rw [fac]; exact dvd_mul_left _ _
  have z := (Template.weightedObstruction w nd coeff low high grid ib).2.2 n N len hn' odd nodes
  rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_pow] at z
  exact Int.natCast_dvd.mpr ((squareCubeIff hN hk largest).mp z)

end Saving.WalshScale

#print axioms Saving.WalshScale.largestCubeExists
#print axioms Saving.WalshScale.squareCubeIff
#print axioms Saving.WalshScale.weightedMinimum
