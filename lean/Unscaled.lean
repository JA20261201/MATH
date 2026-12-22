import NoScaleBase

/-! The target in every clause is T itself. The upper bound on fractional
bits is min(q, 3 ceil(q/r)). -/
noncomputable section
namespace Saving.NoScale
variable {ι : Type} [Fintype ι] {n l d : ℕ}

def witness (T : Ten ι) (m n q : ℕ) (C : ℝ) (A B E : Ten ι) :=
  CP (liftC A) m ∧ sym A ∧ model T A B E (2^q) ∧ integerRows B ∧
  integerRows ((2:ℝ)^q • A) ∧ integerRows ((2:ℝ)^bits n q • A) ∧
  bound B (C*rootScale n q) ∧ fro E * rootScale n q ≤ C * fro T

def matched (T : Ten ι) (m n : ℕ) :=
  ∃ C ≥ (1:ℝ), ∀ q ≥ 6, ∃ A B E, witness T m n q C A B E

def tight (T : Ten ι) (m n : ℕ) :=
  ∃ C ≥ (1:ℝ), ∃ q₀ : ℕ, ∀ q ≥ q₀,
    ∃ A B E, witness T m n q C A B E ∧ ¬border A (m-1)

lemma matchedOf [DecidableEq ι] {T : Ten ι} {m : ℕ} (hn : 1 ≤ n) (pt : 0 < fro T)
    (h : rawUpper T m n) : matched T m n := by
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
  refine ⟨A,B,E,r,s,a,ib,iq,it,boundUp hb ?_,?_⟩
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

lemma tightOf [DecidableEq ι] {T : Ten ι} {m : ℕ} (law : heightLaw T m n) (h : matched T m n) :
    tight T m n := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨_,_,η,hη,a,ha⟩ := law C hC
  obtain ⟨b,hb⟩ := scaleEventually n (C/η)
  refine ⟨C,hC,max (max a b) 6,?_⟩
  intro q hq
  obtain ⟨A,B,E,w⟩ := u q (by omega)
  refine ⟨A,B,E,w,?_⟩
  obtain ⟨r,s,v,ib,_,_,hB,hE⟩ := w
  have pp := scaleOne n q
  have le : fro E ≤ η * fro T := by
    have e := (div_lt_iff₀ hη).mp (hb q (by omega))
    apply le_of_mul_le_mul_right _ (by linarith : 0 < rootScale n q)
    apply hE.trans
    rw [mul_right_comm η,mul_comm η]
    exact mul_le_mul_of_nonneg_right e.le (Real.sqrt_nonneg _)
  exact (ha q (by omega) (border_of_cp r) s v ib hB
    (one_le_mul_of_one_le_of_one_le hC pp) le).2 le_rfl

def conclusion (T : Ten ι) (m n : ℕ) :=
  fullRank T ∧ heightLaw T m n ∧ precisionLaw T m n ∧ matched T m n ∧ tight T m n

/-- For r=n+1 ≥ 3 we need neither an integral target nor an external scale. -/
theorem unscaled [DecidableEq ι] {T : Ten ι} (td : rationalDiag T)
    (hn : 2 ≤ n) (hl : 1 ≤ l) (dim : Fintype.card ι = l*(n+2)) :
    conclusion T (l*(n+1)) n := by
  have ns := diagRegular (rationalComplex td)
  have h := heightSharp ns hl dim
  have pt := froPos ns (by rw [dim]; positivity)
  have u := matchedOf (by omega : 1 ≤ n) pt (build hn td dim)
  exact ⟨originalRank (rationalComplex td),h,precisionSharp td hl dim,u,tightOf h u⟩

open WalshScale

theorem unscaledXor (hn : 2 ≤ n) (hl : 1 ≤ l) (dim : 2^d = l*(n+2)) :
    conclusion (xorTable d) (l*(n+1)) n :=
  unscaled (xorDiagonal d) hn hl (by simp [Bits,dim])

theorem xorSeven : conclusion (xorTable 3) 7 6 :=
  unscaledXor (l:=1) (n:=6) (by decide) (by decide) (by decide)

theorem xorFifteen : conclusion (xorTable 4) 15 14 :=
  unscaledXor (l:=1) (n:=14) (by decide) (by decide) (by decide)

end Saving.NoScale
end

#print axioms Saving.NoScale.unscaled
#print axioms Saving.NoScale.unscaledXor
#print axioms Saving.NoScale.xorSeven
#print axioms Saving.NoScale.xorFifteen
