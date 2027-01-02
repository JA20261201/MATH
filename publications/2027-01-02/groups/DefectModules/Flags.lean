import Std

namespace Cycle330.Flags

/-- Prefix mass in the first n positions; position zero may be used
    as the first finite-length tag. A final tag can represent infinity. -/
def prefixMass (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixMass f n + f n

/-- Rectangular prefixMass mass (exclusive bounds on either axis). -/
def table (m : Nat → Nat → Nat) (i j : Nat) : Nat :=
  prefixMass (fun x => prefixMass (m x) j) i

theorem prefix_step (f : Nat → Nat) (n : Nat) :
    prefixMass f (n + 1) - prefixMass f n = f n := by
  simp [prefixMass]

theorem table_first_diff (m : Nat → Nat → Nat) (i j : Nat) :
    table m (i + 1) j - table m i j = prefixMass (m i) j := by
  exact prefix_step (fun x => prefixMass (m x) j) i

theorem table_double_diff (m : Nat → Nat → Nat) (i j : Nat) :
    (table m (i + 1) (j + 1) - table m i (j + 1)) -
    (table m (i + 1) j - table m i j) = m i j := by
  rw [table_first_diff, table_first_diff, prefix_step]

/-- Rectangular tables recover every cell on a finite tagged domain,
    including cells whose row or column is the final infinity tag.
    The table at count bound is needed, not just those below it. -/
theorem table_inj_on (m n : Nat → Nat → Nat) (I J : Nat)
    (h : ∀ i j, i ≤ I → j ≤ J → table m i j = table n i j) :
    ∀ i j, i < I → j < J → m i j = n i j := by
  intro i j hi hj
  rw [← table_double_diff m i j, ← table_double_diff n i j]
  rw [h (i+1) (j+1) (by omega) (by omega),
      h i (j+1) (by omega) (by omega),
      h (i+1) j (by omega) (by omega),
      h i j (by omega) (by omega)]

/-- For any fixed finite thresholds, encode finite lengths below
    the threshold and infinity at the last index. Assumption is
    that every finite length that occurs is at most the threshold. -/
def lengthTag (top : Nat) : Option Nat → Nat
  | none => top
  | some n => n

theorem tag_inj (top : Nat) (a b : Option Nat)
    (ha : ∀ n, a = some n → n < top)
    (hb : ∀ n, b = some n → n < top)
    (e : lengthTag top a = lengthTag top b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some n =>
      have hn := hb n rfl
      simp [lengthTag] at e
      omega
  | some n =>
    cases b with
    | none =>
      have hn := ha n rfl
      simp [lengthTag] at e
      omega
    | some m =>
      simp [lengthTag] at e
      simp [e]

/-- Endpoint admissibility, expressed purely as a subset property.
    A witness is a lift in the kernel of A. -/
def admissible {O E O1 : Type} (A : O → E) (B : E → O1)
    (u : O → O1) (zeroE : E) (e : E) : Prop :=
  ∃ x, A x = zeroE ∧ u x = B e

/-- Any candidate extension has its image inside D. -/
theorem extension_image_subset {Z O E O1 : Type}
    (A : O → E) (B : E → O1) (u : O → O1) (zeroE : E)
    (v : Z → E) (c : Z → O)
    (square : ∀ z, u (c z) = B (v z))
    (nilpotent : ∀ z, A (c z) = zeroE) :
    ∀ z, admissible A B u zeroE (v z) := by
  intro z
  exact ⟨c z, nilpotent z, square z⟩

/-- Given a section on the admissible subset, all of D is attainable.
    This set-level claim also applies to a linear section when given. -/
theorem maximal_endpoint_image {O E O1 : Type}
    (A : O → E) (B : E → O1) (u : O → O1) (zeroE : E)
    (c : {e : E // admissible A B u zeroE e} → O)
    (square : ∀ z, u (c z) = B z.val)
    (nilpotent : ∀ z, A (c z) = zeroE) :
    (∀ z, A (c z) = zeroE ∧ u (c z) = B z.val) ∧
    (∀ e, admissible A B u zeroE e ↔
      ∃ z : {e : E // admissible A B u zeroE e}, z.val = e) := by
  constructor
  · intro z; exact ⟨nilpotent z, square z⟩
  · intro e; constructor
    · intro he; exact ⟨⟨e, he⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact z.property

/-- Every endpoint can be reached exactly when all endpoints
    admit a kernel lift. The converse constructs a set-theoretic
    section; linearity is not claimed. -/
theorem surjective_extension_iff {O E O1 : Type}
    (A : O → E) (B : E → O1) (u : O → O1) (zeroE : E) :
    (∃ c : E → O, ∀ e, A (c e) = zeroE ∧ u (c e) = B e) ↔
    (∀ e, admissible A B u zeroE e) := by
  constructor
  · rintro ⟨c,h⟩ e
    exact ⟨c e, h e⟩
  · intro h
    exact ⟨fun e => Classical.choose (h e),
      fun e => Classical.choose_spec (h e)⟩

end Cycle330.Flags

#print axioms Cycle330.Flags.prefixMass
#print axioms Cycle330.Flags.table
#print axioms Cycle330.Flags.prefix_step
#print axioms Cycle330.Flags.table_first_diff
#print axioms Cycle330.Flags.table_double_diff
#print axioms Cycle330.Flags.table_inj_on
#print axioms Cycle330.Flags.lengthTag
#print axioms Cycle330.Flags.tag_inj
#print axioms Cycle330.Flags.admissible
#print axioms Cycle330.Flags.extension_image_subset
#print axioms Cycle330.Flags.maximal_endpoint_image
#print axioms Cycle330.Flags.surjective_extension_iff
