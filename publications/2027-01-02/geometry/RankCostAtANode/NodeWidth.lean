import Std

/-!
# Width of the scalar (d = 1) node problem

The base is an arbitrary type S of parameter points. The allowed maps
S → K merely contain the distinct constant maps zero and one; no
closure under sums, products or division is needed.

Each label has prescribed common-zero predicates Z and T, two lists
of h scalar columns X and Y, and c common columns C. The concatenation
C,X,Y must be nonzero at every point for every label. We prove the exact
width criterion and minimum total rank h+c, with empty families and
empty column lists allowed.

The reduction of particular geometric or module-theoretic families to
these scalar matrix data is not formalized here.
-/
namespace NodeWidth

def ZeroAt {S K : Type} (zero : K) {h : Nat}
    (cols : Fin h → S → K) (s : S) : Prop :=
  ∀ j, cols j s = zero

def Expressible {S K : Type} (zero : K) (allowed : (S → K) → Prop)
    (Z : S → Prop) (h : Nat) : Prop :=
  ∃ cols : Fin h → S → K,
    (∀ j, allowed (cols j)) ∧ (∀ s, Z s ↔ ZeroAt zero cols s)

/-- Zero padding: adding zero columns leaves the entire common-zero set
unchanged, without requiring any other algebraic closure of allowed maps. -/
theorem expressible_pad {S K : Type} {zero : K} {allowed : (S → K) → Prop}
    {Z : S → Prop} {h h' : Nat} (zero_allowed : allowed (fun _ => zero))
    (hle : h ≤ h') (hex : Expressible zero allowed Z h) :
    Expressible zero allowed Z h' := by
  obtain ⟨cols, ha, hz⟩ := hex
  let padded : Fin h' → S → K :=
    fun j => if hj : j.val < h then cols ⟨j.val, hj⟩ else fun _ => zero
  refine ⟨padded, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < h
    · simpa [padded, hj] using ha ⟨j.val, hj⟩
    · simpa [padded, hj] using zero_allowed
  · intro s
    constructor
    · intro hs j
      by_cases hj : j.val < h
      · exact by simpa [padded, hj] using (hz s).mp hs ⟨j.val, hj⟩
      · simp [padded, hj]
    · intro hs
      apply (hz s).mpr
      intro j
      have hv := hs (Fin.castLE hle j)
      simpa [padded, j.isLt] using hv

/-- With no columns every point belongs to the common-zero set. -/
theorem expressible_zero_iff {S K : Type} (zero : K)
    (allowed : (S → K) → Prop) (Z : S → Prop) :
    Expressible zero allowed Z 0 ↔ ∀ s, Z s := by
  constructor
  · rintro ⟨cols, ha, hz⟩ s
    apply (hz s).mpr
    intro j
    exact Fin.elim0 j
  · intro hz
    refine ⟨fun j => Fin.elim0 j, ?_, ?_⟩
    · intro j
      exact Fin.elim0 j
    · intro s
      exact ⟨fun _ j => Fin.elim0 j, fun _ => hz s⟩

/-- A single constant one expresses the empty zero set. -/
theorem empty_set_one {S K : Type} (zero one : K)
    (allowed : (S → K) → Prop) (h01 : one ≠ zero)
    (one_allowed : allowed (fun _ => one)) :
    Expressible zero allowed (fun _ => False) 1 := by
  refine ⟨fun _ _ => one, fun _ => one_allowed, ?_⟩
  intro s
  constructor
  · intro hf
    exact False.elim hf
  · intro h
    exact h01 (h ⟨0, by decide⟩)

/-- A nonempty set of natural numbers has a least member. This is
proved by strong recursion, not assumed as a width oracle. -/
theorem least_nat_exists (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  classical
  obtain ⟨n, hn⟩ := hex
  have hrec : ∀ n, P n → ∃ k, P k ∧ ∀ m, P m → k ≤ m := fun n =>
    Nat.strongRecOn n (motive := fun n => P n → ∃ k, P k ∧ ∀ m, P m → k ≤ m)
      (fun n ih hn => by
        by_cases hs : ∃ m, m < n ∧ P m
        · obtain ⟨m, hmn, hm⟩ := hs
          exact ih m hmn hm
        · refine ⟨n, hn, ?_⟩
          intro m hm
          exact Nat.le_of_not_gt (fun hmn => hs ⟨m, hmn, hm⟩))
  exact hrec n hn

noncomputable def minimumWidth {S K : Type} {zero : K}
    {allowed : (S → K) → Prop} {Z : S → Prop}
    (hex : ∃ h, Expressible zero allowed Z h) : Nat :=
  Classical.choose (least_nat_exists _ hex)

theorem minimumWidth_spec {S K : Type} {zero : K}
    {allowed : (S → K) → Prop} {Z : S → Prop}
    (hex : ∃ h, Expressible zero allowed Z h) :
    Expressible zero allowed Z (minimumWidth hex) ∧
      ∀ h, Expressible zero allowed Z h → minimumWidth hex ≤ h :=
  Classical.choose_spec (least_nat_exists _ hex)

theorem expressible_iff_width {S K : Type} {zero : K}
    {allowed : (S → K) → Prop} {Z : S → Prop}
    (zero_allowed : allowed (fun _ => zero))
    (hex : ∃ h, Expressible zero allowed Z h) (h : Nat) :
    Expressible zero allowed Z h ↔ minimumWidth hex ≤ h := by
  constructor
  · exact (minimumWidth_spec hex).2 h
  · intro hle
    exact expressible_pad zero_allowed hle (minimumWidth_spec hex).1

def maxOver {I : Type} : List I → (I → Nat) → Nat
  | [], _ => 0
  | i :: xs, f => max (f i) (maxOver xs f)

theorem maxOver_le_iff {I : Type} (xs : List I) (f : I → Nat) (h : Nat) :
    maxOver xs f ≤ h ↔ ∀ i, i ∈ xs → f i ≤ h := by
  induction xs with
  | nil =>
    constructor
    · intro _ i hi
      simp at hi
    · intro _
      exact Nat.zero_le h
  | cons i xs ih =>
    change max (f i) (maxOver xs f) ≤ h ↔ ∀ j, j ∈ i :: xs → f j ≤ h
    rw [Nat.max_le, ih]
    constructor
    · rintro ⟨hi, ht⟩ j hj
      rcases List.mem_cons.mp hj with he | he
      · simpa [he] using hi
      · exact ht j he
    · intro hAll
      exact ⟨hAll i (by simp), fun j hj => hAll j (by simp [hj])⟩

/-- Finite labelled zero-set specification. Labels are enumerated by
a finite list (repetitions harmless), possibly the empty list. -/
structure Specification (S K I : Type) where
  zero : K
  one : K
  one_ne_zero : one ≠ zero
  allowed : (S → K) → Prop
  zero_allowed : allowed (fun _ => zero)
  one_allowed : allowed (fun _ => one)
  Z : I → S → Prop
  T : I → S → Prop
  labels : List I
  full : ∀ i, i ∈ labels
  leftRep : ∀ i, ∃ h, Expressible zero allowed (Z i) h
  rightRep : ∀ i, ∃ h, Expressible zero allowed (T i) h

/-- Scalar matrix data. The rank-one quotient row is surjective exactly
when its concatenated entries are not all zero at any parameter point. -/
structure MatrixData {S K I : Type} (P : Specification S K I) (c h : Nat) where
  C : I → Fin c → S → K
  X : I → Fin h → S → K
  Y : I → Fin h → S → K
  allowedC : ∀ i j, P.allowed (C i j)
  allowedX : ∀ i j, P.allowed (X i j)
  allowedY : ∀ i j, P.allowed (Y i j)
  zeroX : ∀ i s, P.Z i s ↔ ZeroAt P.zero (X i) s
  zeroY : ∀ i s, P.T i s ↔ ZeroAt P.zero (Y i) s
  nonzero : ∀ i s, ¬ (ZeroAt P.zero (C i) s ∧
    ZeroAt P.zero (X i) s ∧ ZeroAt P.zero (Y i) s)

def Feasible {S K I : Type} (P : Specification S K I) (c h : Nat) : Prop :=
  Nonempty (MatrixData P c h)

def Overlap {S K I : Type} (P : Specification S K I) : Prop :=
  ∃ i s, P.Z i s ∧ P.T i s

/-- Exact feasibility criterion for all labels simultaneously.
Necessity follows by evaluating at an overlap point. Sufficiency
constructs X/Y from their individual representations and takes every
common column to be constant one. -/
theorem feasible_iff_expressible {S K I : Type}
    (P : Specification S K I) (c h : Nat) :
    Feasible P c h ↔
      (∀ i, Expressible P.zero P.allowed (P.Z i) h ∧
        Expressible P.zero P.allowed (P.T i) h) ∧
      (Overlap P → 1 ≤ c) := by
  constructor
  · rintro ⟨D⟩
    refine ⟨?_, ?_⟩
    · intro i
      exact ⟨⟨D.X i, D.allowedX i, D.zeroX i⟩,
        ⟨D.Y i, D.allowedY i, D.zeroY i⟩⟩
    · rintro ⟨i, s, hz, ht⟩
      by_cases hc : 1 ≤ c
      · exact hc
      · have hcz : c = 0 := by omega
        subst c
        exact False.elim (D.nonzero i s
          ⟨fun j => Fin.elim0 j, (D.zeroX i s).mp hz, (D.zeroY i s).mp ht⟩)
  · rintro ⟨hex, hov⟩
    let X : I → Fin h → S → K := fun i => Classical.choose (hex i).1
    let Y : I → Fin h → S → K := fun i => Classical.choose (hex i).2
    have hx : ∀ i, (∀ j, P.allowed (X i j)) ∧
        (∀ s, P.Z i s ↔ ZeroAt P.zero (X i) s) :=
      fun i => Classical.choose_spec (hex i).1
    have hy : ∀ i, (∀ j, P.allowed (Y i j)) ∧
        (∀ s, P.T i s ↔ ZeroAt P.zero (Y i) s) :=
      fun i => Classical.choose_spec (hex i).2
    refine ⟨{
      C := fun _ _ _ => P.one
      X := X
      Y := Y
      allowedC := fun _ _ => P.one_allowed
      allowedX := fun i => (hx i).1
      allowedY := fun i => (hy i).1
      zeroX := fun i => (hx i).2
      zeroY := fun i => (hy i).2
      nonzero := ?_
    }⟩
    intro i s hall
    have hz := ((hx i).2 s).mpr hall.2.1
    have ht := ((hy i).2 s).mpr hall.2.2
    have hc := hov ⟨i, s, hz, ht⟩
    exact P.one_ne_zero (hall.1 ⟨0, by omega⟩)

noncomputable def requiredWidth {S K I : Type} (P : Specification S K I) : Nat :=
  maxOver P.labels (fun i => max (minimumWidth (P.leftRep i))
    (minimumWidth (P.rightRep i)))

noncomputable def overlapFlag {S K I : Type} (P : Specification S K I) : Nat := by
  classical
  exact if Overlap P then 1 else 0

/-- A shared width is enough precisely when it dominates the largest
individual least width. This also proves that padding across labels
does not impose any additional compatibility condition. -/
theorem requiredWidth_iff {S K I : Type}
    (P : Specification S K I) (h : Nat) :
    requiredWidth P ≤ h ↔
      ∀ i, Expressible P.zero P.allowed (P.Z i) h ∧
        Expressible P.zero P.allowed (P.T i) h := by
  unfold requiredWidth
  rw [maxOver_le_iff]
  constructor
  · intro hw i
    have hi := Nat.max_le.mp (hw i (P.full i))
    exact ⟨(expressible_iff_width P.zero_allowed (P.leftRep i) h).mpr hi.1,
      (expressible_iff_width P.zero_allowed (P.rightRep i) h).mpr hi.2⟩
  · intro hex i hi
    exact Nat.max_le.mpr
      ⟨(expressible_iff_width P.zero_allowed (P.leftRep i) h).mp (hex i).1,
       (expressible_iff_width P.zero_allowed (P.rightRep i) h).mp (hex i).2⟩

theorem overlapFlag_le_iff {S K I : Type}
    (P : Specification S K I) (c : Nat) :
    overlapFlag P ≤ c ↔ (Overlap P → 1 ≤ c) := by
  classical
  by_cases ho : Overlap P
  · simp [overlapFlag, ho]
  · simp [overlapFlag, ho]

theorem feasible_iff_bounds {S K I : Type}
    (P : Specification S K I) (c h : Nat) :
    Feasible P c h ↔ requiredWidth P ≤ h ∧ overlapFlag P ≤ c := by
  rw [feasible_iff_expressible, ← requiredWidth_iff, ← overlapFlag_le_iff]

/-- The advertised minimum, both attained and a lower bound for every
scalar matrix realization, not just for those of the constructed shape. -/
theorem exact_rank_minimum {S K I : Type} (P : Specification S K I) :
    Feasible P (overlapFlag P) (requiredWidth P) ∧
      ∀ c h, Feasible P c h → requiredWidth P + overlapFlag P ≤ h + c := by
  refine ⟨(feasible_iff_bounds P _ _).mpr ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_⟩
  intro c h hf
  have hh := (feasible_iff_bounds P c h).mp hf
  exact Nat.add_le_add hh.1 hh.2

def RankRealizable {S K I : Type} (P : Specification S K I) (r : Nat) : Prop :=
  ∃ c h, h + c = r ∧ Feasible P c h

/-- All larger ranks are attainable too, by padding the common columns. -/
theorem rank_realizable_iff {S K I : Type} (P : Specification S K I) (r : Nat) :
    RankRealizable P r ↔ requiredWidth P + overlapFlag P ≤ r := by
  constructor
  · rintro ⟨c, h, hr, hf⟩
    rw [← hr]
    exact (exact_rank_minimum P).2 c h hf
  · intro hl
    let c := r - requiredWidth P
    have heq : requiredWidth P + c = r := by dsimp [c]; omega
    have hc : overlapFlag P ≤ c := by dsimp [c]; omega
    exact ⟨c, requiredWidth P, heq,
      (feasible_iff_bounds P c (requiredWidth P)).mpr ⟨Nat.le_refl _, hc⟩⟩

/-- There are no constraints when there are no labels. -/
theorem empty_labels_zero {S K I : Type} (P : Specification S K I)
    (h : P.labels = []) : Feasible P 0 0 := by
  have hnone : ∀ i : I, False := by
    intro i
    have hi := P.full i
    rw [h] at hi
    simp at hi
  apply (feasible_iff_expressible P 0 0).mpr
  exact ⟨fun i => False.elim (hnone i), fun ⟨i, _, _⟩ => False.elim (hnone i)⟩

/-- The empty base makes all zero-set and nonzero-row constraints vacuous. -/
theorem empty_base_zero {S K I : Type} (P : Specification S K I)
    (h : ∀ _s : S, False) : Feasible P 0 0 := by
  apply (feasible_iff_expressible P 0 0).mpr
  refine ⟨?_, ?_⟩
  · intro i
    exact ⟨(expressible_zero_iff P.zero P.allowed (P.Z i)).mpr
        (fun s => False.elim (h s)),
      (expressible_zero_iff P.zero P.allowed (P.T i)).mpr
        (fun s => False.elim (h s))⟩
  · rintro ⟨i, s, hs⟩
    exact False.elim (h s)

#print axioms expressible_pad
#print axioms expressible_zero_iff
#print axioms empty_set_one
#print axioms least_nat_exists
#print axioms minimumWidth_spec
#print axioms expressible_iff_width
#print axioms maxOver_le_iff
#print axioms feasible_iff_expressible
#print axioms requiredWidth_iff
#print axioms feasible_iff_bounds
#print axioms exact_rank_minimum
#print axioms rank_realizable_iff
#print axioms empty_labels_zero
#print axioms empty_base_zero

end NodeWidth
