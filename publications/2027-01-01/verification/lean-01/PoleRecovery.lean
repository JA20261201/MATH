import Std

/-!
# Pole-period recovery (abstract additive core)
Source: Hexagon 2701.00273v1 / certXiv 2701.00005v1,
Proposition labelled prop:period.

No analytic assertions are encoded here. The additive pole axis, additive
integer period maps, absence of cancellation, and incommensurability are
explicit inputs. The finite exceptional-set and eventual equality conclusions
are proved for arbitrary finite lists and all integers, without sampling.
-/

namespace PoleRecovery

/-- The associative, left-cancellative addition used by the argument.
An additive group (e.g. the imaginary axis) supplies these laws. -/
structure Axis (A : Type) where
  add : A → A → A
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  cancel : ∀ x y z, add x y = add x z → y = z

/-- An integer period map. -/
structure Period {A : Type} (S : Axis A) where
  step : Int → A
  add_step : ∀ m n, step (m + n) = S.add (step m) (step n)

/-- No nonzero target-period multiple equals a multiple of the other period. -/
def Independent {A : Type} {S : Axis A} (p q : Period S) : Prop :=
  ∀ k m : Int, p.step k = q.step m → k = 0

/-- Two distinct points of a target-period sequence cannot lie on a single
incommensurable progression. -/
theorem at_most_one {A : Type} {S : Axis A} (p q : Period S)
    (ind : Independent p q) (x y : A) (k₁ k₂ m₁ m₂ : Int)
    (h₁ : S.add x (p.step k₁) = S.add y (q.step m₁))
    (h₂ : S.add x (p.step k₂) = S.add y (q.step m₂)) :
    k₁ = k₂ := by
  have hk : k₁ = k₂ + (k₁ - k₂) := by omega
  have hm : m₁ = m₂ + (m₁ - m₂) := by omega
  have h₃ : S.add (S.add x (p.step k₂)) (p.step (k₁ - k₂)) =
      S.add (S.add y (q.step m₂)) (q.step (m₁ - m₂)) := by
    rw [S.assoc, S.assoc, ← p.add_step, ← q.add_step, ← hk, ← hm]
    exact h₁
  rw [h₂] at h₃
  have h₄ := S.cancel _ _ _ h₃
  have h₅ := ind (k₁ - k₂) (m₁ - m₂) h₄
  omega

/-- A non-target progression contributes only at its supported points.
The order function permits arbitrary natural-valued multiplicities. -/
structure Other {A : Type} {S : Axis A} (p : Period S) where
  base : A
  period : Period S
  order : A → Nat
  support : ∀ z, order z ≠ 0 → ∃ m : Int, z = S.add base (period.step m)
  independent : Independent p period

theorem nonzero_unique {A : Type} {S : Axis A} {p : Period S}
    (q : Other p) (x : A) {k₁ k₂ : Int}
    (h₁ : q.order (S.add x (p.step k₁)) ≠ 0)
    (h₂ : q.order (S.add x (p.step k₂)) ≠ 0) :
    k₁ = k₂ := by
  obtain ⟨m₁, h₁'⟩ := q.support _ h₁
  obtain ⟨m₂, h₂'⟩ := q.support _ h₂
  exact at_most_one p q.period q.independent x q.base k₁ k₂ m₁ m₂ h₁' h₂'

/-- A finite list of exceptional indices, with at most one entry per
non-target progression. Repeated exceptional indices are harmless. -/
theorem finite_exceptional_indices {A : Type} {S : Axis A} {p : Period S}
    (qs : List (Other p)) (x : A) :
    ∃ e : List Int, e.length ≤ qs.length ∧
      ∀ k : Int, k ∈ e ↔
        ∃ q ∈ qs, q.order (S.add x (p.step k)) ≠ 0 := by
  classical
  induction qs with
  | nil =>
    exact ⟨[], by simp, by simp⟩
  | cons q qs ih =>
    obtain ⟨e, hlen, he⟩ := ih
    by_cases hit : ∃ k : Int, q.order (S.add x (p.step k)) ≠ 0
    · obtain ⟨j, hj⟩ := hit
      refine ⟨j :: e, by simp only [List.length_cons]; omega, ?_⟩
      intro k
      simp only [List.mem_cons]
      constructor
      · intro h
        rcases h with hk | hk
        · subst k
          exact ⟨q, Or.inl rfl, hj⟩
        · obtain ⟨v, hv, hv'⟩ := (he k).mp hk
          exact ⟨v, Or.inr hv, hv'⟩
      · rintro ⟨v, hv | hv, hv'⟩
        · subst v
          exact Or.inl (nonzero_unique q x hv' hj)
        · exact Or.inr ((he k).mpr ⟨v, hv, hv'⟩)
    · refine ⟨e, by simp only [List.length_cons]; omega, ?_⟩
      intro k
      constructor
      · intro hk
        obtain ⟨v, hv, hv'⟩ := (he k).mp hk
        exact ⟨v, List.mem_cons.mpr (Or.inr hv), hv'⟩
      · rintro ⟨v, hv, hv'⟩
        rcases List.mem_cons.mp hv with h | h
        · subst v
          exact False.elim (hit ⟨k, hv'⟩)
        · exact (he k).mpr ⟨v, h, hv'⟩

/-- An explicit two-sided bound for indices in any finite list. -/
def exceptionBound (e : List Int) : Nat :=
  (e.map Int.natAbs).sum

theorem mem_abs_le_bound {k : Int} {e : List Int} (h : k ∈ e) :
    k.natAbs ≤ exceptionBound e := by
  induction e with
  | nil => simp at h
  | cons j es ih =>
    simp only [List.mem_cons] at h
    simp only [exceptionBound, List.map_cons, List.sum_cons]
    rcases h with hj | he
    · subst k
      omega
    · have hle := ih he
      unfold exceptionBound at hle
      omega

/-- Sum of contributions from the finitely many non-target progressions. -/
def otherOrder {A : Type} {S : Axis A} {p : Period S}
    (qs : List (Other p)) (z : A) : Nat :=
  (qs.map (fun q => q.order z)).sum

theorem otherOrder_zero {A : Type} {S : Axis A} {p : Period S}
    (qs : List (Other p)) (z : A)
    (h : ∀ q ∈ qs, q.order z = 0) :
    otherOrder qs z = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq := h q (by simp)
    have hs : ∀ v ∈ qs, v.order z = 0 := by
      intro v hv
      exact h v (List.mem_cons.mpr (Or.inr hv))
    simp only [otherOrder, List.map_cons, List.sum_cons, hq, Nat.zero_add]
    exact ih hs

/-- Target-period recovery: the finite pole divisor sum is eventually
constant along the target progression as |k| tends to infinity. -/
theorem eventual_recovery {A : Type} {S : Axis A} (p : Period S)
    (target total : A → Nat)
    (periodic : ∀ z k, target (S.add z (p.step k)) = target z)
    (qs : List (Other p))
    (sum_orders : ∀ z, total z = target z + otherOrder qs z)
    (x : A) :
    ∃ B : Nat, ∀ k : Int, B < k.natAbs →
      total (S.add x (p.step k)) = target x := by
  obtain ⟨e, _, he⟩ := finite_exceptional_indices qs x
  refine ⟨exceptionBound e, ?_⟩
  intro k hk
  have hz : ∀ q ∈ qs, q.order (S.add x (p.step k)) = 0 := by
    intro q hq
    by_cases h : q.order (S.add x (p.step k)) = 0
    · exact h
    · have hm := (he k).mpr ⟨q, hq, h⟩
      have hb := mem_abs_le_bound hm
      omega
  rw [sum_orders, periodic, otherOrder_zero _ _ hz, Nat.add_zero]

/-- Equality of total pole orders forces equality of target contributions,
provided the two decompositions both have the recovery hypotheses. -/
theorem recover_unique {A : Type} {S : Axis A} (p : Period S)
    (t₁ t₂ total : A → Nat)
    (h₁ : ∀ z k, t₁ (S.add z (p.step k)) = t₁ z)
    (h₂ : ∀ z k, t₂ (S.add z (p.step k)) = t₂ z)
    (qs₁ qs₂ : List (Other p))
    (s₁ : ∀ z, total z = t₁ z + otherOrder qs₁ z)
    (s₂ : ∀ z, total z = t₂ z + otherOrder qs₂ z)
    (x : A) : t₁ x = t₂ x := by
  obtain ⟨B₁, e₁⟩ := eventual_recovery p t₁ total h₁ qs₁ s₁ x
  obtain ⟨B₂, e₂⟩ := eventual_recovery p t₂ total h₂ qs₂ s₂ x
  let k : Int := Int.ofNat (B₁ + B₂ + 1)
  have hk₁ : B₁ < k.natAbs := by
    dsimp [k]
    omega
  have hk₂ : B₂ < k.natAbs := by
    dsimp [k]
    omega
  exact (e₁ k hk₁).symm.trans (e₂ k hk₂)

#print axioms at_most_one
#print axioms nonzero_unique
#print axioms finite_exceptional_indices
#print axioms mem_abs_le_bound
#print axioms otherOrder_zero
#print axioms eventual_recovery
#print axioms recover_unique

end PoleRecovery
