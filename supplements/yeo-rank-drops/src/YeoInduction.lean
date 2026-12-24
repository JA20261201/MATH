import YeoInductionCore
import SchurGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace YeoInduction
/-- Equality adds two explicitly conditional facts:
(1) equality for the nonsingular case gives a corrected block of operator
norm coercivity at least d-1, represented here by stable;
(2) a singular matrix with a stable deletion yields the scalar Schur
identity and bound below. The scalar contradiction itself is proved. -/
structure EqualityPremises {S : Type*} (M : Model S) (d t : ℕ) : Prop where
  stable_of_equality : ∀ x k, ¬ M.singular x → k ≤ M.height x →
    M.energy x = k*t → M.stable x
  schur_witness : ∀ x I y, M.deletion x I y → M.singular x → M.stable y →
    ∃ a s : ℝ,
      (d:ℝ)+a=s ∧ |s| ≤ ((I:ℝ)-a^2)/(2*((d:ℝ)-1))

/-- Equality implies nonsingularity for t≤2d and t<d². This statement
still carries explicit Premises and EqualityPremises hypotheses. -/
theorem equality_nonsingular {S : Type*} {M : Model S} {d t : ℕ}
    (hd : 2 ≤ d) (hdpow : d=2 ∨ 4≤d) (hthi : t ≤ 2*d) (hsq : t < d^2)
    (P : Premises M d t) (E : EqualityPremises M d t) :
    ∀ k x, k ≤ M.height x → M.energy x = k*t → ¬ M.singular x := by
  have lower (k : ℕ) (x : S) (hk : k ≤ M.height x) : k*t ≤ M.energy x := by
    simpa [Nat.min_eq_left hthi] using incident_induction hd P k x hk
  intro k
  induction k with
  | zero =>
    intro x _ hE hS
    obtain ⟨I,hI,hbig⟩ := P.singular_incident x hS
    obtain ⟨y,hy⟩ := P.delete_exists x I hI
    have h := P.delete_energy x I y hy
    simp only [Nat.zero_mul] at hE
    omega
  | succ k ih =>
    intro x hH hE hS
    have cap (I : ℕ) (hI : I ∈ M.incident x) : I ≤ t := by
      obtain ⟨y,hy⟩ := P.delete_exists x I hI
      have hh := P.delete_height x I y hy
      have hl := lower k y (by omega)
      have he := P.delete_energy x I y hy
      rw [Nat.succ_mul] at hE
      omega
    by_cases hc : ∀ I ∈ M.incident x, I ≤ 2*d-1
    · obtain ⟨I,hI,hbig⟩ := P.singular_incident x hS
      have hlow : 2*d-1 ≤ t := hbig.trans (cap I hI)
      obtain ⟨L,hvalid,hheight,henergy,⟨B,hB,hBs⟩⟩ := P.split x hS hc
      have hlt := block_sum_strict t L
        (fun B hB => (block_equality_range hd hlow hthi hsq (hvalid B hB)).1)
        ⟨B,hB,(block_equality_range hd hlow hthi hsq (hvalid B hB)).2 hBs⟩
      have hmul := Nat.mul_le_mul_left t (hH.trans hheight)
      rw [mul_comm t (k+1)] at hmul
      exact (not_lt_of_ge (by omega : blockEnergy L ≤ t*blockHeight L)) hlt
    · push Not at hc
      obtain ⟨I,hI,hbig⟩ := hc
      have hcap := cap I hI
      have heq : t = 2*d := by omega
      have hie : I=t := by omega
      obtain ⟨y,hy⟩ := P.delete_exists x I hI
      have hh := P.delete_height x I y hy
      have he := P.delete_energy x I y hy
      rw [Nat.succ_mul] at hE
      have hk : k ≤ M.height y := by omega
      have heY : M.energy y = k*t := by omega
      have hns := ih y hk heY
      have stable := E.stable_of_equality y k hns hk heY
      obtain ⟨a,s,h1,h2⟩ := E.schur_witness x I y hy hS stable
      have hd4 : 4 ≤ d := by
        rcases hdpow with he | he
        · subst d; omega
        · exact he
      have hreal : (4:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd4
      have hrealI : (I:ℝ) = 2*(d:ℝ) := by exact_mod_cast hie.trans heq
      rw [hrealI] at h2
      exact RezeYeo.schurIncidentImpossible (d:ℝ) a s hreal h1 h2

#print axioms incident_induction
#print axioms equality_nonsingular
end YeoInduction
