import ModErrors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Functional-row obstruction: no bound on the dimension or the number
of nonempty rows. A primitive kernel coordinate forces a long simple path. -/
namespace ModThreeSteps
variable {ι : Type*}
variable {m : ℤ}
def Phase (m d : ℤ) (k : ℕ) (x : ℤ) : Prop :=
  ∃ u : ℤ, ¬ m ∣ u ∧ x = d^k*u
private lemma phase_not_big {d : ℤ} (hd : d ≠ 0) {k : ℕ} {x : ℤ}
    (h : Phase m d k x) : ¬ (m*d^k ∣ x) := by
  obtain ⟨u,hu,rfl⟩ := h
  rintro ⟨t,ht⟩
  apply hu
  refine ⟨t,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero k hd) (b := u) (c := m*t)
  linear_combination ht
private lemma phase_separates {d : ℤ} (hd : d ≠ 0) (he : m ∣ d)
    {k l : ℕ} (hkl : k < l) {x y : ℤ} (hx : Phase m d k x) (hy : Phase m d l y) : x ≠ y := by
  intro eq
  obtain ⟨u,_hu,hy⟩ := hy
  have hdiv := pow_dvd_pow d (Nat.succ_le_of_lt hkl)
  have hsmall : m*d^k ∣ d^(k+1) := by
    rw [pow_succ]
    rcases he with ⟨t,ht⟩
    refine ⟨t,?_⟩
    nth_rw 2 [ht]
    ring
  exact phase_not_big hd hx (eq ▸ (hy ▸ dvd_mul_of_dvd_left (dvd_trans hsmall hdiv) u))
private lemma next_phase {d Q : ℤ} {k : ℕ} (prec : m*d^k ∣ Q)
    {x y z a : ℤ} (ha : ModErrors.Sign a) (hp : Phase m d k x)
    (eq : d*(x+Q*z)+a*y=0) : Phase m d (k+1) y := by
  obtain ⟨u,hu,rx⟩ := hp
  obtain ⟨t,rt⟩ := prec
  rw [rx,rt] at eq
  have hs : ¬m ∣ u+m*(t*z) := by
    intro hh
    have : m ∣ (u+m*(t*z))-m*(t*z) := dvd_sub hh (dvd_mul_right _ _)
    exact hu (by simpa using this)
  rcases ha with rfl | rfl
  · refine ⟨-(u+m*(t*z)), fun h => hs (dvd_neg.mp h), ?_⟩
    rw [pow_succ]; linear_combination eq
  · refine ⟨u+m*(t*z),hs,?_⟩
    rw [pow_succ]; linear_combination -eq

/-- If Q is divisible by m*d^n, a kernel coordinate not divisible by m
forces a path of length n+1 with strictly separated d-adic phases. -/
theorem iterate_functional {d Q : ℤ} (hd : d ≠ 0) (he : m ∣ d)
    (n : ℕ) (prec : m*d^n ∣ Q) (f : ι → Option (ι × ℤ)) (x z : ι → ℤ)
    (sg : ∀i j a, f i=some (j,a) → ModErrors.Sign a)
    (hx : ∀i, d*(x i+Q*z i) + (match f i with | none => 0 | some (j,a) => a*x j) = 0)
    (p : ι) (odd : ¬m ∣ x p) :
    ∃ v : ℕ → ι, v 0=p ∧ (∀ k, k≤n → ∃ a, f (v k) = some (v (k+1), a)) ∧
      ∀ k l, k<l → l≤n+1 → v k ≠ v l := by
  classical
  let nxt (i : ι) := ((f i).map Prod.fst).getD i
  let v : ℕ → ι := Nat.rec p (fun _ i => nxt i)
  have vz : v 0=p := rfl
  have vs (k : ℕ) : v (k+1)=nxt (v k) := rfl
  have pk (k : ℕ) (hk : k≤n) : m*d^k ∣ Q :=
    dvd_trans (mul_dvd_mul_left m (pow_dvd_pow d hk)) prec
  have step (k : ℕ) (hk : k≤n) (ph : Phase m d k (x (v k))) :
      ∃ a, f (v k)=some (v (k+1),a) ∧ Phase m d (k+1) (x (v (k+1))) := by
    have hh := hx (v k)
    cases hF : f (v k) with
    | none =>
      simp [hF] at hh
      have hz := hh.resolve_left hd
      have : x (v k) = -(Q*z (v k)) := by omega
      exact (phase_not_big hd ph (this ▸ dvd_neg.mpr (dvd_mul_of_dvd_left (pk k hk) _))).elim
    | some pair =>
      obtain ⟨j,a⟩ := pair
      have hv : v (k+1)=j := by simp [vs,nxt,hF]
      rw [hv]
      refine ⟨a,rfl,?_⟩
      apply next_phase (pk k hk) (sg _ _ _ hF) ph (z := z (v k))
      simpa [hF] using hh
  have ph (k : ℕ) : k≤n+1 → Phase m d k (x (v k)) := by
    induction k with
    | zero => intro _; exact ⟨x p,odd,by simp [vz]⟩
    | succ k ih =>
      intro hk
      obtain ⟨_,_,hp⟩ := step k (by omega) (ih (by omega))
      exact hp
  refine ⟨v,vz,?_,?_⟩
  · intro k hk; obtain ⟨a,hh,_⟩ := step k hk (ph k (by omega)); exact ⟨a,hh⟩
  · intro k l hkl hl heq
    exact phase_separates hd he hkl (ph k (by omega)) (ph l hl) (congrArg x heq)
#print axioms iterate_functional
end ModThreeSteps
