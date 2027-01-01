import Std

/-!
# Pole-period recovery (abstract additive core)
Source: Hexagon 2701.00273v1 / certXiv 2701.00005v1,
Proposition labelled prop:period.

No analytic assertions are encoded here. The additive pole axis, additive
integer period maps, absence of cancellation, and incommensurability are
explicit inputs to the original section below. The new PrimePeriods section
derives incommensurability from prime divisibility and logarithm interfaces.
The finite exceptional-set and eventual equality conclusions are proved for
arbitrary finite lists and all integers, without sampling.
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

/-!
Prime-period independence. This extends the earlier abstract recovery proof.
Primality is encoded by the fact that a prime has only 1 and itself as
divisors. The Euclidean divisibility property is derived below. Logarithms and the
cross-multiplication of inverse periods are external analytic interfaces;
no independence of the prime periods is assumed.
-/
namespace PrimePeriods
open PoleRecovery

structure EuclidPrime (p : Nat) : Prop where
  gtOne : 1 < p
  divisors : ∀ d : Nat, d ∣ p → d = 1 ∨ d = p


theorem EuclidPrime.euclid {p : Nat} (hp : EuclidPrime p) (a b : Nat)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.divisors (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg | hg
  · exact Or.inr ((Nat.coprime_iff_gcd_eq_one.mpr hg).dvd_of_dvd_mul_left h)
  · exact Or.inl (hg ▸ Nat.gcd_dvd_right p a)

theorem dvd_power_base {p q : Nat} (hp : EuclidPrime p) (n : Nat)
    (h : p ∣ q ^ n) : p ∣ q := by
  induction n with
  | zero =>
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) (by simpa using h)
    have hgt := hp.gtOne
    omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    cases hp.euclid _ _ h with
    | inl hq => exact ih hq
    | inr hq => exact hq

theorem dvd_own_power {p a : Nat} (ha : 0 < a) : p ∣ p ^ a := by
  cases a with
  | zero => omega
  | succ a =>
    refine ⟨p ^ a, ?_⟩
    rw [Nat.pow_succ, Nat.mul_comm]

/-- Distinct prime powers cannot agree if even the first exponent is positive.
The second exponent need not be positive. -/
theorem prime_power_ne {p q a b : Nat} (hp : EuclidPrime p)
    (hq : EuclidPrime q) (different : p ≠ q) (ha : 0 < a) :
    p ^ a ≠ q ^ b := by
  intro h
  have hdiv : p ∣ q ^ b := h ▸ dvd_own_power (p := p) ha
  have hbase := dvd_power_base hp b hdiv
  cases hq.divisors p hbase with
  | inl h1 => have hgt := hp.gtOne; omega
  | inr he => exact different he

/-- External interface for the ordered real logarithm. 'magnitude'
takes a signed integer multiple to its absolute magnitude, using positivity
of log(n) for n>1. The two power/absolute-value identities and injectivity
on positive integers are sufficient; no prime-specific relation is assumed. -/
structure LogLaws (H : Type) where
  log : Nat → H
  integerMultiple : H → Int → H
  naturalMultiple : H → Nat → H
  magnitude : H → H
  positiveInjective : ∀ a b : Nat, 0 < a → 0 < b → log a = log b → a = b
  powerLaw : ∀ n a : Nat, 1 < n → naturalMultiple (log n) a = log (n ^ a)
  magnitudeLaw : ∀ (n : Nat) (k : Int), 1 < n →
    magnitude (integerMultiple (log n) k) = naturalMultiple (log n) k.natAbs

/-- Signed integer log multiples of distinct primes cannot coincide with
a nonzero first integer multiplier, by absolute values and prime powers. -/
theorem distinct_log_multiples {H : Type} (L : LogLaws H)
    {p q : Nat} (hp : EuclidPrime p) (hq : EuclidPrime q)
    (different : p ≠ q) (u v : Int)
    (h : L.integerMultiple (L.log p) u = L.integerMultiple (L.log q) v) :
    u = 0 := by
  have hh := congrArg L.magnitude h
  rw [L.magnitudeLaw p u hp.gtOne, L.magnitudeLaw q v hq.gtOne,
      L.powerLaw p _ hp.gtOne, L.powerLaw q _ hq.gtOne] at hh
  have pp : 0 < p := by have := hp.gtOne; omega
  have pq : 0 < q := by have := hq.gtOne; omega
  have he := L.positiveInjective _ _ (Nat.pow_pos pp) (Nat.pow_pos pq) hh
  by_cases hu : u = 0
  · exact hu
  · have hpos : 0 < u.natAbs := by
      have hn : u.natAbs ≠ 0 := fun hz => hu (Int.natAbs_eq_zero.mp hz)
      omega
    exact False.elim (prime_power_ne hp hq different hpos he)

/-- The other place has residue cardinality q^f.  The cross relation is
the direct analytic identity obtained by multiplying an equality
k/log(p)=m/log(q^f) by the two nonzero logarithms and the common period
numerator. It is an equality interface, not an incommensurability premise. -/
theorem independent_prime_periods {A H : Type} {S : Axis A}
    (L : LogLaws H) {p q f : Nat} (hp : EuclidPrime p) (hq : EuclidPrime q)
    (different : p ≠ q) (hf : 0 < f) (P Q : Period S)
    (cross : ∀ k m : Int, P.step k = Q.step m →
      L.integerMultiple (L.log q) (Int.ofNat f * k) =
      L.integerMultiple (L.log p) m) :
    Independent P Q := by
  intro k m h
  have hz := distinct_log_multiples L hq hp (Ne.symm different)
    (Int.ofNat f * k) m (cross k m h)
  have habs := congrArg Int.natAbs hz
  rw [Int.natAbs_mul] at habs
  simp at habs
  have hk : k.natAbs = 0 := by
    rcases Nat.mul_eq_zero.mp habs with z | z
    · omega
    · exact z
  exact Int.natAbs_eq_zero.mp hk

/-- A non-target Euler progression indexed by its rational prime and
positive residue degree. The arithmetic independence is now derived. -/
structure EulerProgression {A H : Type} {S : Axis A}
    (L : LogLaws H) (p : Nat) (P : Period S) where
  q : Nat
  prime : EuclidPrime q
  different : p ≠ q
  f : Nat
  positiveDegree : 0 < f
  base : A
  period : Period S
  order : A → Nat
  support : ∀ z, order z ≠ 0 → ∃ m : Int, z = S.add base (period.step m)
  cross : ∀ k m : Int, P.step k = period.step m →
      L.integerMultiple (L.log q) (Int.ofNat f * k) =
      L.integerMultiple (L.log p) m

def EulerProgression.toOther {A H : Type} {S : Axis A}
    {L : LogLaws H} {p : Nat} {P : Period S}
    (hp : EuclidPrime p) (q : EulerProgression L p P) : Other P where
  base := q.base
  period := q.period
  order := q.order
  support := q.support
  independent := independent_prime_periods L hp q.prime q.different
    q.positiveDegree P q.period q.cross

def eulerOtherOrder {A H : Type} {S : Axis A}
    {L : LogLaws H} {p : Nat} {P : Period S}
    (qs : List (EulerProgression L p P)) (z : A) : Nat :=
  (qs.map (fun q => q.order z)).sum

theorem eulerOtherOrder_eq {A H : Type} {S : Axis A}
    {L : LogLaws H} {p : Nat} {P : Period S}
    (hp : EuclidPrime p) (qs : List (EulerProgression L p P)) (z : A) :
    otherOrder (qs.map (EulerProgression.toOther hp)) z =
      eulerOtherOrder qs z := by
  simp only [otherOrder, eulerOtherOrder, List.map_map]
  rfl

/-- The unbounded eventual equality for distinct rational primes, without
an independent-period premise. Finiteness, support, periodicity, and the
sum of noncancelling orders are the remaining Euler inputs. -/
theorem eventual_prime_recovery {A H : Type} {S : Axis A} (L : LogLaws H)
    {p : Nat} (hp : EuclidPrime p) (P : Period S)
    (target total : A → Nat)
    (periodic : ∀ z k, target (S.add z (P.step k)) = target z)
    (qs : List (EulerProgression L p P))
    (sum_orders : ∀ z, total z = target z + eulerOtherOrder qs z)
    (x : A) :
    ∃ B : Nat, ∀ k : Int, B < k.natAbs →
      total (S.add x (P.step k)) = target x := by
  apply eventual_recovery P target total periodic (qs.map (EulerProgression.toOther hp))
  intro z
  rw [eulerOtherOrder_eq hp qs z]
  exact sum_orders z

#print axioms EuclidPrime.euclid
#print axioms dvd_power_base
#print axioms dvd_own_power
#print axioms prime_power_ne
#print axioms distinct_log_multiples
#print axioms independent_prime_periods
#print axioms eventual_prime_recovery

end PrimePeriods
