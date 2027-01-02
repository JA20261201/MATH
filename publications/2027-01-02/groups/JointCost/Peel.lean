import Std

/- C329, thm:binary. Zero-based columns. Use I as the finite set of
   strings, rows its enumeration, M the ambient additive space.
   Only the indicated laws of a linear relation are needed. -/
namespace Peel

structure System (k M I : Type) [Zero k] [Zero M] [Add M] where
  smul : k → M → M
  R : M → M → Prop
  az : ∀ x : M, x + 0 = x
  za : ∀ x : M, 0 + x = x
  smZero : ∀ c, smul c 0 = 0
  zeroSm : ∀ v, smul 0 v = 0
  rz : R 0 0
  ra : ∀ {x y u v}, R x y → R u v → R (x + u) (y + v)
  rs : ∀ c {x y}, R x y → R (smul c x) (smul c y)
  rows : List I
  len : I → Nat
  a : I → Nat → M
  start : ∀ i, R 0 (a i 0)
  next : ∀ i j, j+1 < len i → R (a i j) (a i (j+1))

variable {k M I : Type} [Zero k] [Zero M] [Add M] (D : System k M I)

def reach : Nat → M → Prop
  | 0, x => x = 0
  | n+1, x => ∃ y, D.R x y ∧ reach n y

theorem step (n : Nat) (x : M) (h : reach D n x) : reach D (n+1) x := by
  induction n generalizing x with
  | zero =>
    change x = 0 at h
    subst x
    exact ⟨0, D.rz, rfl⟩
  | succ n ih =>
    obtain ⟨y, r, v⟩ := h
    exact ⟨y, r, ih y v⟩

theorem mono {n m : Nat} {x : M} (h : n ≤ m) (v : reach D n x) : reach D m x := by
  induction h with
  | refl => exact v
  | step _ ih => exact step D _ x ih

def combo (c : I → k) (x : I → M) : List I → M
  | [] => 0
  | i :: l => D.smul (c i) (x i) + combo c x l

theorem vanish (c : I → k) (x : I → M) (l : List I)
    (h : ∀ i ∈ l, D.smul (c i) (x i) = 0) : combo D c x l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [combo, h i (by simp), D.za]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

def head (c : I → k) := combo D c (fun i => D.a i 0) D.rows

def Valid (c : Nat → I → k) := ∀ j i, D.len i ≤ j → c j i = 0

def cell (t j : Nat) (i : I) := if t ≤ j then D.a i (j-t) else 0

def total (c : Nat → I → k) (t : Nat) : Nat → M
  | 0 => 0
  | m+1 => combo D (c m) (cell D t m) D.rows + total c t m

theorem column {c : Nat → I → k} (hc : Valid D c) (t j : Nat) (l : List I) :
    D.R (combo D (c j) (cell D (t+1) j) l) (combo D (c j) (cell D t j) l) := by
  induction l with
  | nil => exact D.rz
  | cons i l ih =>
    apply D.ra _ ih
    by_cases h : D.len i ≤ j
    · rw [hc j i h, D.zeroSm, D.zeroSm]
      exact D.rz
    apply D.rs
    by_cases ht : j < t
    · rw [cell, cell, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact D.rz
    by_cases he : j = t
    · subst j
      simpa [cell, show ¬ t+1 ≤ t by omega] using D.start i
    have e : j-t = (j-(t+1))+1 := by omega
    rw [cell, cell, ite_eq_left (by omega), ite_eq_left (by omega), e]
    exact D.next i _ (by omega)

theorem pair {c : Nat → I → k} (hc : Valid D c) (t n : Nat) :
    D.R (total D c (t+1) n) (total D c t n) := by
  induction n with
  | zero => exact D.rz
  | succ n ih => exact D.ra (column D hc t n D.rows) ih

theorem empty (c : Nat → I → k) (t n : Nat) (h : n ≤ t) :
    total D c t n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, ih (by omega), D.az]
    apply vanish
    intro i _
    rw [cell, ite_eq_right (by omega), D.smZero]

theorem top (c : Nat → I → k) (n : Nat) : total D c n (n+1) = head D (c n) := by
  rw [total, empty D c n n (by omega), D.az]
  have eq : cell D n n = fun i => D.a i 0 := by funext i; simp [cell]
  rw [eq, head]

/- A path of m steps from the original sum lengthens by one for
   each backward shift of all of its retained positions. -/
theorem backward {c : Nat → I → k} (hc : Valid D c) (n m : Nat)
    (h : reach D m (total D c 0 n)) (t : Nat) :
    reach D (m+t) (total D c t n) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ⟨_, pair D hc t n, ih⟩

theorem lastReach {c : Nat → I → k} (hc : Valid D c) (n m : Nat)
    (h : reach D m (total D c 0 (n+1))) :
    reach D (m+n) (head D (c n)) := by
  have h' := backward D hc (n+1) m h n
  rw [top] at h'
  exact h'

/- The selected mask permits the weakest head-depth hypothesis to
   be imposed separately on each of the selected levels. -/
def Supported (sel : I → Nat → Prop) (c : Nat → I → k) :=
  ∀ j i, ¬ sel i j → c j i = 0

def Adapt (sel : I → Nat → Prop) (m : Nat) :=
  ∀ j (b : I → k), (∀ i, D.len i ≤ j → b i = 0) →
    (∀ i, ¬ sel i j → b i = 0) →
    reach D (m+j) (head D b) → ∀ i ∈ D.rows, b i = 0

theorem elimination (sel : I → Nat → Prop) (m : Nat)
    (adapt : Adapt D sel m) {c : Nat → I → k} (hc : Valid D c)
    (hs : Supported sel c) (n : Nat) (h : reach D m (total D c 0 n)) :
    ∀ j, j < n → ∀ i ∈ D.rows, c j i = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have htop := adapt n (c n) (hc n) (hs n) (lastReach D hc n m h)
    have van : combo D (c n) (cell D 0 n) D.rows = 0 :=
      vanish D _ _ _ (fun i hi => by rw [htop i hi, D.zeroSm])
    rw [total, van, D.za] at h
    intro j hj
    by_cases eq : j = n
    · subst j; exact htop
    · exact ih h j (by omega)

theorem independent (adapt : Adapt D (fun _ _ => True) 0)
    {c : Nat → I → k} (hc : Valid D c) (n : Nat) (h : total D c 0 n = 0) :
    ∀ j, j < n → ∀ i ∈ D.rows, c j i = 0 :=
  elimination D _ 0 adapt hc (fun _ _ h => False.elim (h trivial)) n h

theorem independentModuloKernel (sel : I → Nat → Prop)
    (adapt : Adapt D sel 1) {c : Nat → I → k} (hc : Valid D c)
    (hs : Supported sel c) (n : Nat) (h : D.R (total D c 0 n) 0) :
    ∀ j, j < n → ∀ i ∈ D.rows, c j i = 0 :=
  elimination D sel 1 adapt hc hs n ⟨0,h,rfl⟩


section Bipartite
variable {U0 U1 : Type} [Zero U0] [Zero U1]

def Rel (d : U1 → U0 → Prop) (g : U0 → U1 → Prop)
    (a b : U0 × U1) : Prop := d a.2 b.1 ∧ g a.1 b.2


def Stages (d : U1 → U0 → Prop) (g : U0 → U1 → Prop) :
    Nat → (U0 → Prop) × (U1 → Prop)
  | 0 => (fun a => a = 0, fun a => a = 0)
  | n+1 => (fun a => ∃ b, g a b ∧ (Stages d g n).2 b,
            fun a => ∃ b, d a b ∧ (Stages d g n).1 b)

def Path (d : U1 → U0 → Prop) (g : U0 → U1 → Prop) :
    Nat → U0 × U1 → Prop
  | 0, a => a = (0,0)
  | n+1, a => ∃ b, Rel d g a b ∧ Path d g n b

theorem splitReach (d : U1 → U0 → Prop) (g : U0 → U1 → Prop)
    (n : Nat) (a : U0 × U1) :
    Path d g n a ↔ (Stages d g n).1 a.1 ∧ (Stages d g n).2 a.2 := by
  induction n generalizing a with
  | zero =>
    cases a
    simp [Path, Stages]
  | succ n ih =>
    constructor
    · rintro ⟨b, ⟨hd,hg⟩, hp⟩
      obtain ⟨h0,h1⟩ := (ih b).mp hp
      exact ⟨⟨b.2,hg,h1⟩,⟨b.1,hd,h0⟩⟩
    · rintro ⟨⟨b, hg, hp1⟩,⟨c, hd, hp0⟩⟩
      exact ⟨(c,b),⟨hd,hg⟩,(ih _).mpr ⟨hp0,hp1⟩⟩

def PowReach {V : Type} (R : V → V → Prop) (C : V → Prop) : Nat → V → Prop
  | 0, a => C a
  | n+1, a => ∃ b, R a b ∧ PowReach R C n b

def Comp {A B : Type} (f : A → B → Prop) (g : B → A → Prop)
    (a b : A) : Prop := ∃ c, f a c ∧ g c b

theorem stagesEven (d : U1 → U0 → Prop) (g : U0 → U1 → Prop) (n : Nat) :
    ((Stages d g (2*n)).1 = PowReach (Comp g d) (fun a => a = 0) n) ∧
    ((Stages d g (2*n)).2 = PowReach (Comp d g) (fun a => a = 0) n) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Stages, Stages]
    constructor <;> funext a <;> apply propext
    · change (∃ b, g a b ∧ ∃ c, d b c ∧ (Stages d g (2*n)).1 c) ↔ _
      rw [ih.1]
      constructor
      · rintro ⟨b,hb,c,hc,hr⟩
        exact ⟨c,⟨b,hb,hc⟩,hr⟩
      · rintro ⟨c,⟨b,hb,hc⟩,hr⟩
        exact ⟨b,hb,c,hc,hr⟩
    · change (∃ b, d a b ∧ ∃ c, g b c ∧ (Stages d g (2*n)).2 c) ↔ _
      rw [ih.2]
      constructor
      · rintro ⟨b,hb,c,hc,hr⟩
        exact ⟨c,⟨b,hb,hc⟩,hr⟩
      · rintro ⟨c,⟨b,hb,hc⟩,hr⟩
        exact ⟨b,hb,c,hc,hr⟩

theorem stagesOdd (d : U1 → U0 → Prop) (g : U0 → U1 → Prop) (n : Nat) :
    ((Stages d g (2*n+1)).1 = PowReach (Comp g d) (fun a => g a 0) n) ∧
    ((Stages d g (2*n+1)).2 = PowReach (Comp d g) (fun a => d a 0) n) := by
  induction n with
  | zero =>
    constructor <;> funext a <;> apply propext <;> simp [Stages, PowReach]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega, Stages, Stages]
    constructor <;> funext a <;> apply propext
    · change (∃ b, g a b ∧ ∃ c, d b c ∧ (Stages d g (2*n+1)).1 c) ↔ _
      rw [ih.1]
      constructor
      · rintro ⟨b,hb,c,hc,hr⟩
        exact ⟨c,⟨b,hb,hc⟩,hr⟩
      · rintro ⟨c,⟨b,hb,hc⟩,hr⟩
        exact ⟨b,hb,c,hc,hr⟩
    · change (∃ b, d a b ∧ ∃ c, g b c ∧ (Stages d g (2*n+1)).2 c) ↔ _
      rw [ih.2]
      constructor
      · rintro ⟨b,hb,c,hc,hr⟩
        exact ⟨c,⟨b,hb,hc⟩,hr⟩
      · rintro ⟨c,⟨b,hb,hc⟩,hr⟩
        exact ⟨b,hb,c,hc,hr⟩

end Bipartite

section Binary
variable (oddHead : I → Bool) (life : I → Option Nat)

def InOne (i : I) (j : Nat) : Prop := oddHead i = true ↔ j % 2 = 0

def BeforeDeath (i : I) (j : Nat) : Prop :=
  match life i with
  | none => True
  | some l => j < if oddHead i then 2*l else 2*l+1

def RetainedLength (i : I) : Nat :=
  match life i with
  | none => if oddHead i then 1 else 2
  | some l => if oddHead i then 2*l else 2*l+1

theorem retainedBeforeDeath (i : I) (j : Nat) (h : j < RetainedLength oddHead life i) :
    BeforeDeath oddHead life i j := by
  unfold RetainedLength at h
  unfold BeforeDeath
  split at h
  · simp_all
  · exact h

theorem selectedBeforeDeath (i : I) (j : Nat) (h : j < RetainedLength oddHead life i)
    (h1 : InOne oddHead i j) : BeforeDeath oddHead life i (j+1) := by
  unfold RetainedLength at h
  unfold BeforeDeath
  unfold InOne at h1
  split at h
  · simp_all
  · rename_i l hl
    split at h <;> rename_i ho
    · simp only [ho, ↓reduceIte]
      have hj : j%2=0 := h1.mp ho
      omega
    · have hj : j%2≠0 := fun hz => ho (h1.mpr hz)
      have ofalse : oddHead i = false := by
        cases he : oddHead i
        · rfl
        · exact False.elim (ho he)
      simp only [ofalse, Bool.false_eq_true, ↓reduceIte]
      omega

/- A head filtration adapted to exact lifetimes gives these two
   independence criteria. The lifetime condition concerns every
   coefficient with nonzero value; persistent entries have no cutoff. -/
theorem binaryIndependent
    (lengths : ∀ i, D.len i = RetainedLength oddHead life i)
    (adapt : ∀ t (c : I → k), (∀ i, ¬ BeforeDeath oddHead life i t → c i = 0) →
      reach D t (head D c) → ∀ i ∈ D.rows, c i = 0)
    {c : Nat → I → k} (hc : Valid D c) (n : Nat)
    (h : total D c 0 n = 0) :
    ∀ j, j < n → ∀ i ∈ D.rows, c j i = 0 := by
  apply independent D _ hc n h
  intro j b hb _ hr
  apply adapt j b _ (by simpa using hr)
  intro i hi
  apply hb
  by_cases he : D.len i ≤ j
  · exact he
  · exfalso
    have v : j < RetainedLength oddHead life i := by rw [← lengths]; omega
    exact hi (retainedBeforeDeath oddHead life i j v)

theorem binaryIndependentModuloKernel
    (lengths : ∀ i, D.len i = RetainedLength oddHead life i)
    (adapt : ∀ t (c : I → k), (∀ i, ¬ BeforeDeath oddHead life i t → c i = 0) →
      reach D t (head D c) → ∀ i ∈ D.rows, c i = 0)
    {c : Nat → I → k} (hc : Valid D c) (hs : Supported (InOne oddHead) c)
    (n : Nat) (h : D.R (total D c 0 n) 0) :
    ∀ j, j < n → ∀ i ∈ D.rows, c j i = 0 := by
  apply independentModuloKernel D _ _ hc hs n h
  intro j b hb bs hr
  apply adapt (1+j) b _ hr
  intro i hi
  by_cases hlen : D.len i ≤ j
  · exact hb i hlen
  by_cases hp : InOne oddHead i j
  · exfalso
    apply hi
    rw [Nat.add_comm]
    apply selectedBeforeDeath oddHead life i j _ hp
    rw [← lengths]
    omega
  · exact bs i hp


def CountOne (odd : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => CountOne odd n + if (odd = true ↔ n%2 = 0) then 1 else 0

theorem countOne (odd : Bool) (n : Nat) :
    CountOne odd n = if odd then (n+1)/2 else n/2 := by
  induction n with
  | zero => cases odd <;> decide
  | succ n ih =>
    rw [CountOne, ih]
    cases odd <;> by_cases he : n%2 = 0 <;> simp [he] <;> omega

theorem selectedCount (i : I) :
    CountOne (oddHead i) (RetainedLength oddHead life i) =
      match life i with
      | none => 1
      | some l => l := by
  rw [countOne]
  unfold RetainedLength
  cases life i <;> cases oddHead i <;> simp <;> omega

theorem otherCount (i : I) :
    RetainedLength oddHead life i - CountOne (oddHead i) (RetainedLength oddHead life i) =
      match life i with
      | none => if oddHead i then 0 else 1
      | some l => if oddHead i then l else l+1 := by
  rw [selectedCount]
  unfold RetainedLength
  cases life i <;> cases oddHead i <;> simp <;> omega

end Binary
end Peel

#print axioms Peel.reach
#print axioms Peel.step
#print axioms Peel.mono
#print axioms Peel.combo
#print axioms Peel.vanish
#print axioms Peel.head
#print axioms Peel.Valid
#print axioms Peel.cell
#print axioms Peel.total
#print axioms Peel.column
#print axioms Peel.pair
#print axioms Peel.empty
#print axioms Peel.top
#print axioms Peel.backward
#print axioms Peel.lastReach
#print axioms Peel.Supported
#print axioms Peel.Adapt
#print axioms Peel.elimination
#print axioms Peel.independent
#print axioms Peel.independentModuloKernel
#print axioms Peel.Rel
#print axioms Peel.Stages
#print axioms Peel.Path
#print axioms Peel.splitReach
#print axioms Peel.PowReach
#print axioms Peel.Comp
#print axioms Peel.stagesEven
#print axioms Peel.stagesOdd
#print axioms Peel.InOne
#print axioms Peel.BeforeDeath
#print axioms Peel.RetainedLength
#print axioms Peel.retainedBeforeDeath
#print axioms Peel.selectedBeforeDeath
#print axioms Peel.binaryIndependent
#print axioms Peel.binaryIndependentModuloKernel
#print axioms Peel.CountOne
#print axioms Peel.countOne
#print axioms Peel.selectedCount
#print axioms Peel.otherCount
