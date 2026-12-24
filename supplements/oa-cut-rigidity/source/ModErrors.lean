import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Integer matrix rigidity for at most two signed entries.
    A directed edge is (row → column). All arithmetic is over ℤ.
    No finite search is used. -/
namespace ModErrors
open Matrix
variable {m : ℤ}
variable {ι : Type*} [DecidableEq ι]
abbrev Sign (a : ℤ) := a = 1 ∨ a = -1
def place (p : ι) (v : ℤ) (i : ι) : ℤ := if i = p then v else 0
def Path (p j s k : ι) : Prop := j = s ∧ p ≠ j ∧ j ≠ k ∧ p ≠ k
private lemma big_even {d u : ℤ} (h : m*d ∣ u) : m ∣ u :=
  dvd_trans (dvd_mul_right m d) h
private lemma dropSign {a t m : ℤ} (h : Sign a) (h' : m ∣ a*t) : m ∣ t := by
  rcases h with rfl | rfl <;> simpa using h'
private lemma zeroRow {d Q u z : ℤ} (hd : d ≠ 0) (hQ : m*d ∣ Q)
    (h : d*(u+Q*z) = 0) : m*d ∣ u := by
  have h1 := (mul_eq_zero.mp h).resolve_left hd
  have : u = -(Q*z) := by omega
  rw [this]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hQ _)
private lemma targetEven {d Q u v z a : ℤ} (hd : m ∣ d) (hs : Sign a)
    (h : d*(u+Q*z)+a*v = 0) : m ∣ v := by
  apply dropSign hs
  have he : a*v = -(d*(u+Q*z)) := by omega
  rw [he]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left hd _)
private lemma loopBig {d Q v z a : ℤ} (hd : m ∣ d) (hQ : m*d ∣ Q)
    (hs : Sign a) (h : d*(v+Q*z)+a*v = 0) : m*d ∣ v := by
  have ev := targetEven hd hs h
  have eQ : m ∣ Q := big_even hQ
  obtain ⟨t,ht⟩ := dvd_add ev (dvd_mul_of_dvd_left eQ z)
  apply dropSign hs
  refine ⟨-t, ?_⟩
  rw [ht] at h
  linear_combination h
private lemma rowEven {d Q u z v : ℤ} (hd : d ≠ 0) (hQ : m*d ∣ Q)
    (hb : m*d ∣ v) (h : d*(u+Q*z)+v = 0) : m ∣ u := by
  obtain ⟨t,rt⟩ := hb
  rw [rt] at h
  have hu : d*(u+Q*z+m*t) = 0 := by linear_combination h
  have hz := (mul_eq_zero.mp hu).resolve_left hd
  have eq : u= -(Q*z) + m*(-t) := by rw [mul_neg]; omega
  rw [eq]
  exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_left (big_even hQ) _)) (dvd_mul_right _ _)

-- This form also allows no errors or just one error: take a or b = 0.
private lemma sameRow {d Q : ℤ} (hd : d ≠ 0) (hed : m ∣ d) (hq : m*d ∣ Q)
    (x z : ι → ℤ) (p j k : ι) (a b : ℤ)
    (diagOK : (if j = p then a else 0) + (if k = p then b else 0) = 0 ∨
       Sign ((if j = p then a else 0) + (if k = p then b else 0)))
    (hx : ∀ i, d*(x i+Q*z i) + place p (a*x j+b*x k) i=0) :
    ∀ i, m ∣ x i := by
  have outside (i : ι) (h : i ≠ p) : m*d ∣ x i := by
    apply zeroRow hd hq
    simpa [place,h] using hx i
  intro i
  by_cases hi : i = p
  · subst i
    let w : ℤ := (if j = p then 0 else a*x j) + (if k = p then 0 else b*x k)
    let c : ℤ := (if j = p then a else 0) + (if k = p then b else 0)
    have wBig : m*d ∣ w := by
      apply dvd_add
      · by_cases h : j=p
        · simp [h]
        · simpa [h] using dvd_mul_of_dvd_right (outside j h) a
      · by_cases h : k=p
        · simp [h]
        · simpa [h] using dvd_mul_of_dvd_right (outside k h) b
    have dec : (a*x j + b*x k) = c*x p + w := by
      by_cases hj : j=p <;> by_cases hk : k=p <;> simp [c,w,hj,hk] <;> ring
    have e : d*(x p+Q*z p) + (c*x p + w)=0 := by
      simpa [← dec,place] using hx p
    change c = 0 ∨ Sign c at diagOK
    rcases diagOK with hz | hs
    · apply rowEven hd hq wBig
      simpa [hz] using e
    · apply dropSign hs
      have eq : c*x p = -(d*(x p+Q*z p)+w) := by omega
      rw [eq]
      exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left hed _) (big_even wBig))
  · exact big_even (outside i hi)

private lemma differentRow {d Q : ℤ} (hd : d ≠ 0) (hed : m ∣ d) (hq : m*d ∣ Q)
    (x z : ι → ℤ) (p j s k : ι) (a b : ℤ) (ha : Sign a) (hb : Sign b)
    (hne : p ≠ s) (hn : ¬Path p j s k)
    (hp : d*(x p+Q*z p) + a*x j=0) (hs : d*(x s+Q*z s) + b*x k=0)
    (outside : ∀ i, i ≠ p → i ≠ s → m*d ∣ x i) : m ∣ x p := by
  by_cases hjp : j=p
  · simpa [hjp] using targetEven hed ha hp
  by_cases hjs : j=s
  · subst j
    by_cases hkp : k=p
    · simpa [hkp] using targetEven hed hb hs
    by_cases hks : k=s
    · subst k
      exact rowEven hd hq (dvd_mul_of_dvd_right (loopBig hed hq hb hs) a) hp
    exact (hn ⟨rfl,hne,Ne.symm hks,Ne.symm hkp⟩).elim
  exact rowEven hd hq (dvd_mul_of_dvd_right (outside j hjp hjs) a) hp

theorem pairRows {d Q : ℤ} (hd : d ≠ 0) (hed : m ∣ d) (hq : m*d ∣ Q)
    (x z : ι → ℤ) (p j s k : ι) (a b : ℤ) (ha : Sign a) (hb : Sign b)
    (distinct : (p,j) ≠ (s,k)) (hn : ¬Path p j s k) (hn' : ¬Path s k p j)
    (hx : ∀ i, d*(x i+Q*z i) + place p (a*x j) i + place s (b*x k) i = 0) :
    ∀ i, m ∣ x i := by
  by_cases hps : p = s
  · subst s
    have hjk : j ≠ k := fun h => distinct (by rw [h])
    apply sameRow hd hed hq x z p j k a b
    · by_cases hj : j=p <;> by_cases hk : k=p
      · exact (hjk (hj.trans hk.symm)).elim
      · simpa [hj,hk] using (Or.inr ha : a=0 ∨ Sign a)
      · simpa [hj,hk] using (Or.inr hb : b=0 ∨ Sign b)
      · simp [hj,hk]
    · intro i
      by_cases hi : i=p <;> simpa [place,hi,add_assoc] using hx i
  · have hp : d*(x p+Q*z p) + a*x j=0 := by simpa [place,hps] using hx p
    have hs : d*(x s+Q*z s) + b*x k=0 := by simpa [place,Ne.symm hps] using hx s
    have out (i : ι) (hp' : i ≠ p) (hs' : i ≠ s) : m*d ∣ x i := by
      apply zeroRow hd hq
      simpa [place,hp',hs'] using hx i
    intro i
    by_cases hip : i=p
    · subst i; exact differentRow hd hed hq x z p j s k a b ha hb hps hn hp hs out
    by_cases his : i=s
    · subst i; exact differentRow hd hed hq x z s k p j b a hb ha (Ne.symm hps) hn' hs hp
                           (fun i hs hp => out i hp hs)
    exact big_even (out i hip his)

variable [Fintype ι]
def entry (p j : ι) (a : ℤ) : Matrix ι ι ℤ :=
  fun i k => if i=p ∧ k=j then a else 0
private lemma entryVec (p j : ι) (a : ℤ) (x : ι → ℤ) (i : ι) :
    (entry p j a *ᵥ x) i = place p (a*x j) i := by
  by_cases h : i=p
  · simp [mulVec,dotProduct,entry,place,h,ite_mul]
  · simp [mulVec,dotProduct,entry,place,h]

-- Infinite descent turns a parity obstruction into a determinant theorem.
private lemma det_of_even_kernel (hm2 : 2 ≤ m) (M : Matrix ι ι ℤ)
    (h : ∀ x : ι → ℤ, M *ᵥ x=0 → ∀ i, m ∣ x i) : M.det ≠ 0 := by
  intro hm
  obtain ⟨v,hv,hM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hm
  apply hv
  funext i
  have aux : ∀ n : ℕ, ∀ x : ι → ℤ, (x i).natAbs=n → M *ᵥ x=0 → x i=0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hsize hker
      by_cases hzero : x i=0
      · exact hzero
      choose y hy using h x hker
      have hxy : x = (m:ℤ) • y := funext hy
      have hker' : M *ᵥ y=0 := by
        rw [hxy,Matrix.mulVec_smul] at hker
        funext j
        have he := congrFun hker j
        change (m:ℤ)*(M *ᵥ y) j = 0 at he
        exact (mul_eq_zero.mp he).resolve_left (by omega)
      have hi := hy i
      have habs : (x i).natAbs=m.natAbs*(y i).natAbs := by rw [hi,Int.natAbs_mul]
      have hpos : (x i).natAbs ≠ 0 := by simpa using hzero
      have hmn : 2 ≤ m.natAbs := by omega
      have hprod := Nat.mul_le_mul_right (y i).natAbs hmn
      have hlt : (y i).natAbs < n := by omega
      have yy := ih _ hlt y rfl hker'
      simpa [yy] using hi
  exact aux _ v rfl hM

/-- Two signed entries, at distinct positions. Conclusion is *nonzero
determinant*, not unimodularity over ℤ. -/
theorem pair_det_ne_zero {d Q : ℤ} (hm2 : 2 ≤ m) (hd : d ≠ 0) (hed : m ∣ d) (hq : m*d ∣ Q)
    (K : Matrix ι ι ℤ) (p j s k : ι) (a b : ℤ) (ha : Sign a) (hb : Sign b)
    (distinct : (p,j) ≠ (s,k)) (hn : ¬Path p j s k) (hn' : ¬Path s k p j) :
    (d • (1:Matrix ι ι ℤ) + entry p j a + entry s k b + (d*Q) • K).det ≠ 0 := by
  apply det_of_even_kernel hm2
  intro x hker
  apply pairRows hd hed hq x (K *ᵥ x) p j s k a b ha hb distinct hn hn'
  intro i
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at hker
  have eq := congrFun hker i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,entryVec] at eq
  linear_combination eq

/-- The zero- or one-error branch, with no restrictions on the position. -/
theorem atMostOne_det_ne_zero {d Q : ℤ} (hm2 : 2 ≤ m) (hd : d ≠ 0) (hed : m ∣ d) (hq : m*d ∣ Q)
    (K : Matrix ι ι ℤ) (p j : ι) (a : ℤ) (ha : a = 0 ∨ Sign a) :
    (d • (1:Matrix ι ι ℤ) + entry p j a + (d*Q) • K).det ≠ 0 := by
  apply det_of_even_kernel hm2
  intro x hker
  apply sameRow hd hed hq x (K *ᵥ x) p j j a 0
  · by_cases hj : j=p <;> simp [hj,ha]
  · intro i
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at hker
    have eq := congrFun hker i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,entryVec] at eq
    simp only [zero_mul,add_zero]
    linear_combination eq
#print axioms pair_det_ne_zero
#print axioms atMostOne_det_ne_zero

/-- The version without any nonempty-index assumption; it also covers a 0×0 matrix. -/
theorem noError_det_ne_zero {d Q : ℤ} (hm2 : 2 ≤ m) (hd : d ≠ 0) (hq : m*d ∣ Q)
    (K : Matrix ι ι ℤ) : (d • (1:Matrix ι ι ℤ) + (d*Q) • K).det ≠ 0 := by
  apply det_of_even_kernel hm2
  intro x hker i
  apply big_even (d := d)
  apply zeroRow (z := (K *ᵥ x) i) hd hq
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at hker
  have eq := congrFun hker i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
  linear_combination eq

def support (R : Matrix ι ι ℤ) : Finset (ι × ι) :=
  Finset.univ.filter fun u => R u.1 u.2 ≠ 0

/-- Intrinsic form: the perturbation has at most two nonzero entries, each
equal to ±1, and its support contains no directed path on three distinct
vertices. No permutation of labels or choice of enumeration is assumed. -/
theorem sparse_det_ne_zero {d Q : ℤ} (hm2 : 2 ≤ m) (hd : d ≠ 0) (hed : m ∣ d) (hq : m*d ∣ Q)
    (R K : Matrix ι ι ℤ) (hcard : (support R).card ≤ 2)
    (signed : ∀ i j, R i j ≠ 0 → Sign (R i j))
    (noPath : ∀ i j k, R i j ≠ 0 → R j k ≠ 0 → i ≠ j → j ≠ k → i ≠ k → False) :
    (d • (1:Matrix ι ι ℤ) + R + (d*Q) • K).det ≠ 0 := by
  classical
  have hm (i j : ι) : (i,j) ∈ support R ↔ R i j ≠ 0 := by simp [support]
  have hcases : (support R).card = 0 ∨ (support R).card = 1 ∨ (support R).card = 2 := by omega
  rcases hcases with hz | ho | ht
  · have hem := Finset.card_eq_zero.mp hz
    have er : R=0 := by
      ext i j
      by_contra hc
      have hu := (hm i j).mpr hc
      simp [hem] at hu
    simpa [er] using noError_det_ne_zero hm2 hd hq K
  · obtain ⟨⟨p,j⟩,hs⟩ := Finset.card_eq_one.mp ho
    have hp : R p j ≠ 0 := (hm p j).mp (by simp [hs])
    have er : R = entry p j (R p j) := by
      ext u v
      by_cases hp' : u=p ∧ v=j
      · obtain ⟨rfl,rfl⟩ := hp'; simp [entry]
      · simp only [entry,if_neg hp']
        by_contra hv
        have hu := (hm u v).mpr hv
        simp [hs,Prod.mk.injEq] at hu
        exact hp' hu
    simpa only [← er] using atMostOne_det_ne_zero hm2 hd hed hq K p j (R p j) (Or.inr (signed p j hp))
  · obtain ⟨⟨p,j⟩,⟨s,k⟩,hne,hs⟩ := Finset.card_eq_two.mp ht
    have hp : R p j ≠ 0 := (hm p j).mp (by simp [hs])
    have hk : R s k ≠ 0 := (hm s k).mp (by simp [hs])
    have er : R = entry p j (R p j) + entry s k (R s k) := by
      ext u v
      by_cases h1 : u=p ∧ v=j
      · obtain ⟨rfl,rfl⟩ := h1
        have no : ¬(u=s ∧ v=k) := by
          intro h; exact hne (Prod.ext h.1 h.2)
        simp [entry,no]
      by_cases h2 : u=s ∧ v=k
      · obtain ⟨rfl,rfl⟩ := h2; simp [entry,h1]
      · simp [entry,h1,h2]
        by_contra hv
        have hu := (hm u v).mpr hv
        simp [hs,Prod.mk.injEq] at hu
        exact hu.elim h1 h2
    have np : ¬Path p j s k := by
      rintro ⟨rfl,hpj,hjk,hpk⟩; exact noPath p j k hp hk hpj hjk hpk
    have np' : ¬Path s k p j := by
      rintro ⟨rfl,hsk,hkj,hsj⟩; exact noPath s k j hk hp hsk hkj hsj
    have done := pair_det_ne_zero hm2 hd hed hq K p j s k (R p j) (R s k)
      (signed p j hp) (signed s k hk) hne np np'
    rw [add_assoc (d • (1:Matrix ι ι ℤ)) (entry p j _) (entry s k _), ←er] at done
    exact done
#print axioms sparse_det_ne_zero

end ModErrors
