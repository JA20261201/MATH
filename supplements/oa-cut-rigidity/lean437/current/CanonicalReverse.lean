import CanonicalGrid
import ActualReverse

noncomputable section
open OAGeneralCuts OAGeneralRigidity OA9Third OACanonicalCover
namespace OAActualReverse
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

/-- Decoding the certificate's reverse splice equals swapping the physical
row and column of the residual event, on the actual ternary cut. The finite
verification uses ordinary kernel reduction, not an external oracle. -/
theorem canonical_reverse_mix : ∀ h : Fin 3, ∀ r : Fin 81,
    decode (blend (boundedSpec (15 - mask h) r) (boundedSpec (mask h) r) (mask h)) =
    mix (cut h).val true (right h r).val (left h r).val := by
  rw [← lookupFunctions]
  decide

/-- The checker specifies a reverse splice by a Boolean search. Extract the
actual cut and residual cell, together with the physical interpretation of
the certified word. This does not require ordered/distinct support. -/
theorem canonical_reverse_exists (R : List (Fin 81)) (u : ℕ)
    (rev : isReverseWith boundedSpec (R.map Fin.val) u = true) :
    ∃ (h : Fin 3) (r : Fin 81), r ∈ R ∧
      decode u = mix (cut h).val true (right h r).val (left h r).val := by
  obtain ⟨P,hP,rest⟩ := List.any_eq_true.mp rev
  obtain ⟨n,hn,e⟩ := List.any_eq_true.mp rest
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
  have he := beq_iff_eq.mp e
  have ex : ∃ h : Fin 3, mask h = P := by
    simp [cuts] at hP
    rcases hP with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  obtain ⟨h,rfl⟩ := ex
  exact ⟨h,r,hr, (congrArg decode he.symm).trans (canonical_reverse_mix h r)⟩

/-- Every checker-reverse location drawn from actual support cells has
a lift coefficient coprime to the full modulus, not just to a selected prime. -/
theorem matched_certificate_reverse_coprime (q : ℕ) (hq : 2 ≤ q)
    (Z B : W → ℤ) (V E : Tensor 2 (Fin 3))
    (hZ : ∀ w, (Z w:ℂ) = (q:ℂ)*V w)
    (model : ∀ w, V w = indicator TC w + (q:ℂ)*(B w:ℂ) + E w)
    (cp : CPAtMost V 6) (budget : (q:ℝ)^2 * (∑ w, Complex.normSq (E w)) < 4)
    (S : List (Fin 81)) (hS : ∀ r ∈ S, E (decode r) ≠ 0) (u : ℕ)
    (rev : isReverseWith boundedSpec (S.map Fin.val) u = true) :
    IsCoprime (B (decode u)) (q:ℤ) := by
  classical
  obtain ⟨h,r,hr,hu⟩ := canonical_reverse_exists S u rev
  have hn : Fintype.card (Code TC) = 9 := by rw [card_code TC code_full]; decide
  have nz : E (mix (cut h).val true (left h r).val (right h r).val) ≠ 0 := by
    rw [edge_mix]; exact hS r hr
  rw [hu]
  exact matched_grid_reverse_coprime (determines code_full) (cut h) hn q hq
    Z B V E hZ model cp budget (left h r) (right h r) nz

/-- One witness, with the same three physical support cells used by the
checker and the integer lift. The rank-six hypothesis yields the certificate
and the coprimality at all its reverse cells simultaneously. -/
theorem matched_grid_certificate_with_reverse (q : ℕ) (hq : 2 ≤ q)
    (Z B : W → ℤ) (V E : Tensor 2 (Fin 3))
    (hZ : ∀ w, (Z w:ℂ) = (q:ℂ)*V w)
    (model : ∀ w, V w = indicator TC w + (q:ℂ)*(B w:ℂ) + E w)
    (cp : CPAtMost V 6) (budget : (q:ℝ)^2 * (∑ w, Complex.normSq (E w)) < 4) :
    ∃ a b c : Fin 81, a < b ∧ b < c ∧
      (∀ w, E w ≠ 0 ↔ w = decode a ∨ w = decode b ∨ w = decode c) ∧
      allSix a b c ∧ (∃ t, certSpec a b c t = true) ∧
      ∀ u, isReverseWith boundedSpec [a.val,b.val,c.val] u = true →
        IsCoprime (B (decode u)) (q:ℤ) := by
  have h : 2 ≤ (q:ℤ) := by exact_mod_cast hq
  obtain ⟨a,b,c,ab,bc,hs,h6,t,ht⟩ := grid_certificate (m:=(q:ℤ)) h
    (by omega : (q:ℤ) ≠ 0) (dvd_refl _) (dvd_refl _) Z B E V
    (by simpa using hZ) (by simpa using model) cp (by simpa using budget)
  refine ⟨a,b,c,ab,bc,hs,h6,⟨t,ht⟩,?_⟩
  intro u rev
  apply matched_certificate_reverse_coprime q hq Z B V E hZ model cp budget [a,b,c] _ u rev
  intro r hr
  apply (hs _).mpr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp

#print axioms canonical_reverse_mix
#print axioms canonical_reverse_exists
#print axioms matched_certificate_reverse_coprime
#print axioms matched_grid_certificate_with_reverse
end OAActualReverse
