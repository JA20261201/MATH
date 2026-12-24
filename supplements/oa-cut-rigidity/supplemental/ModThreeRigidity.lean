import ModThreeSteps
import ModThreeBlock
import OAEnergy

noncomputable section
namespace ModThreeRigidity
open Matrix
variable {m : ℤ}
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
def NoPath (R : Matrix ι ι ℤ) : Prop :=
  ∀ p j k t : ι, R p j ≠ 0 → R j k ≠ 0 → R k t ≠ 0 →
    p ≠ j → p ≠ k → p ≠ t → j ≠ k → j ≠ t → k ≠ t → False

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

omit [Fintype ι] in
private lemma four_mem {S : Finset (ι×ι)} (hcard : S.card ≤ 3)
    {a b c e : ι×ι} (ha : a∈S) (hb : b∈S) (hc : c∈S) (he : e∈S)
    (hab : a≠b) (hac : a≠c) (hae : a≠e) (hbc : b≠c) (hbe : b≠e) (hce : c≠e) : False := by
  have sub : ({a,b,c,e}:Finset (ι×ι)) ⊆ S := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> assumption
  have bound := Finset.card_le_card sub
  simp [hab,hac,hae,hbc,hbe,hce] at bound
  omega

private lemma two_source {R : Matrix ι ι ℤ} (cap : (ModErrors.support R).card ≤ 3)
    {p j k : ι} (hne : j≠k) (hj : R p j ≠ 0) (hk : R p k ≠ 0) :
    ∃ s, p≠s ∧ ∀ u, u≠p → u≠s → ∀ v, R u v=0 := by
  classical
  have hm (r t : ι) : (r,t) ∈ ModErrors.support R ↔ R r t ≠ 0 := by simp [ModErrors.support]
  by_cases h : ∃s, s≠p ∧ ∃v, R s v≠0
  · obtain ⟨s,hsp,v,hsv⟩ := h
    refine ⟨s,hsp.symm,?_⟩
    intro u hup hus w
    by_contra huw
    apply four_mem cap ((hm _ _).2 hj) ((hm _ _).2 hk) ((hm _ _).2 hsv) ((hm _ _).2 huw)
    all_goals simp [hne,Ne.symm hsp,Ne.symm hup,Ne.symm hus]
  · have hh (s) (hsp : s≠p) (v) : R s v=0 := by
      by_contra hv; exact h ⟨s,hsp,v,hv⟩
    by_cases hjp : p=j
    · exact ⟨k,(hjp ▸ hne),fun u hup _ => hh u hup⟩
    · exact ⟨j,hjp,fun u hup _ => hh u hup⟩

private lemma two_row_parity {R : Matrix ι ι ℤ} (cap : (ModErrors.support R).card ≤ 3)
    (signed : ∀i j, R i j≠0 → ModErrors.Sign (R i j))
    {d Q : ℤ} (hd : d≠0) (he : m∣d) (hq : m*d^2 ∣ Q) (x z : ι→ℤ)
    (eq : ∀i, d*(x i+Q*z i)+(R *ᵥ x) i=0)
    (p s : ι) (hps : p≠s) (only : ∀ u, u≠p → u≠s → ∀ v, R u v=0) : ∀i, m∣x i := by
  classical
  have outside (u) (hup : u≠p) (hus : u≠s) : Q ∣ x u := by
    have er : (R *ᵥ x) u=0 := by simp [Matrix.mulVec,dotProduct,only u hup hus]
    have zz := eq u
    rw [er,add_zero] at zz
    have zz' := (mul_eq_zero.mp zz).resolve_left hd
    refine ⟨-z u,?_⟩
    rw [mul_neg]; omega
  have modrow (i) : Q ∣ d*x i + R i p*x p + R i s*x s := by
    let base : ι → ℤ := fun v => (if v=p then R i p*x p else 0)+(if v=s then R i s*x s else 0)
    have sub (v : ι) : Q ∣ R i v*x v - base v := by
      by_cases hp : v=p
      · simp [base,hp,hps]
      by_cases hs : v=s
      · simp [base,hs,Ne.symm hps]
      · simpa [base,hp,hs] using dvd_mul_of_dvd_right (outside v hp hs) _
    have ds : Q ∣ ∑ v, (R i v*x v - base v) := Finset.dvd_sum fun v _ => sub v
    rw [Finset.sum_sub_distrib] at ds
    have sb : ∑ v, base v = R i p*x p+R i s*x s := by simp [base,Finset.sum_add_distrib]
    rw [sb] at ds
    change Q ∣ (R *ᵥ x) i-(R i p*x p+R i s*x s) at ds
    obtain ⟨t,ht⟩ := ds
    refine ⟨-d*z i-t,?_⟩
    linear_combination eq i - ht
  have nofour : R p p=0 ∨ R p s=0 ∨ R s p=0 ∨ R s s=0 := by
    by_contra! h
    obtain ⟨a,b,c,e⟩ := h
    have mm (i j : ι) (hn : R i j≠0) : (i,j) ∈ ModErrors.support R := by simpa [ModErrors.support] using hn
    apply four_mem cap (mm _ _ a) (mm _ _ b) (mm _ _ c) (mm _ _ e)
    all_goals simp [hps,Ne.symm hps]
  have tr (i j : ι) : ModThreeBlock.Ternary (R i j) := by
    by_cases h : R i j=0
    · exact Or.inl h
    · exact Or.inr (signed i j h)
  have r₁ : Q ∣ (d+R p p)*x p + R p s*x s := by convert modrow p using 1; ring
  have r₂ : Q ∣ R s p*x p+(d+R s s)*x s := by convert modrow s using 1; ring
  obtain ⟨ep,es⟩ := ModThreeBlock.two_rows hd he hq (tr p p) (tr p s) (tr s p) (tr s s) nofour r₁ r₂
  intro i
  by_cases hp : i=p
  · simpa [hp] using ep
  by_cases hs : i=s
  · simpa [hs] using es
  exact dvd_trans (dvd_trans (dvd_mul_right m (d^2)) hq) (outside i hp hs)

omit [DecidableEq ι] in
private lemma func_parity {R : Matrix ι ι ℤ}
    (func : ∀i j k, R i j≠0 → R i k≠0 → j=k)
    (signed : ∀i j, R i j≠0 → ModErrors.Sign (R i j))
    (np : NoPath R) {d Q : ℤ} (hd : d≠0) (he : m∣d) (hq : m*d^2 ∣ Q)
    (x z : ι→ℤ) (eq : ∀i, d*(x i+Q*z i)+(R *ᵥ x) i=0) : ∀i, m∣x i := by
  classical
  let f (i : ι) : Option (ι×ℤ) :=
    if h : ∃j, R i j≠0 then some (h.choose, R i h.choose) else none
  have spec (i j : ι) (a : ℤ) (hh : f i=some (j,a)) : R i j≠0 ∧ a=R i j := by
    unfold f at hh
    split at hh
    next h =>
      obtain ⟨hj,ha⟩ := Prod.mk.inj (Option.some.inj hh)
      exact ⟨hj ▸ h.choose_spec, hj ▸ ha.symm⟩
    next => contradiction
  have eq' (i : ι) : d*(x i+Q*z i)+(match f i with | none => 0 | some (j,a) => a*x j)=0 := by
    have e := eq i
    by_cases h : ∃j, R i j≠0
    · simp only [f,dif_pos h]
      let j := h.choose
      have hj : R i j≠0 := h.choose_spec
      have hr : (R *ᵥ x) i=R i j*x j := by
        change ∑ k, R i k*x k=_
        rw [Finset.sum_eq_single j]
        · intro k _ hk
          have hz : R i k=0 := by by_contra hn; exact hk (func i k j hn hj)
          simp [hz]
        · simp
      simpa only [hr] using e
    · simp only [f,dif_neg h]
      have hz (k) : R i k=0 := by by_contra nie; exact h ⟨k,nie⟩
      simpa [Matrix.mulVec,dotProduct,hz] using e
  have signs (i j a) (h : f i=some (j,a)) : ModErrors.Sign a := by
    obtain ⟨hn,rfl⟩ := spec i j a h; exact signed i j hn
  intro i
  apply Classical.byContradiction
  intro hodd
  obtain ⟨v,_start,arrow,dist⟩ := ModThreeSteps.iterate_functional hd he 2 hq f x z signs eq' i hodd
  have edge (k : ℕ) (hk : k ≤ 2) : R (v k) (v (k+1))≠0 := by
    obtain ⟨a,ha⟩ := arrow k hk; exact (spec _ _ a ha).1
  exact np (v 0) (v 1) (v 2) (v 3) (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide))
    (dist 0 1 (by decide) (by decide)) (dist 0 2 (by decide) (by decide)) (dist 0 3 (by decide) (by decide))
    (dist 1 2 (by decide) (by decide)) (dist 1 3 (by decide) (by decide)) (dist 2 3 (by decide) (by decide))

/-- Three-error matrix rigidity, with an intrinsic support cardinality
hypothesis and a forbidden simple directed path on four distinct vertices. -/
theorem det_ne_zero {d Q : ℤ} (hm2 : 2≤m) (hd : d≠0) (he : m∣d) (hq : m*d^2 ∣ Q)
    (R K : Matrix ι ι ℤ) (cap : (ModErrors.support R).card ≤ 3)
    (signed : ∀i j, R i j≠0 → ModErrors.Sign (R i j)) (np : NoPath R) :
    (d • (1:Matrix ι ι ℤ) + R + (d*Q) • K).det ≠ 0 := by
  apply det_of_even_kernel hm2
  intro x hker
  have eq (i : ι) : d*(x i+Q*(K *ᵥ x) i)+(R *ᵥ x) i=0 := by
    simp only [Matrix.add_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec] at hker
    have eq := congrFun hker i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
    linear_combination eq
  by_cases hf : ∀i j k, R i j≠0 → R i k≠0 → j=k
  · exact func_parity hf signed np hd he hq x _ eq
  · push_neg at hf
    obtain ⟨p,j,k,hj,hk,hne⟩ := hf
    obtain ⟨s,hps,ho⟩ := two_source cap hne hj hk
    exact two_row_parity cap signed hd he hq x _ eq p s hps ho
#print axioms det_ne_zero
end ModThreeRigidity
