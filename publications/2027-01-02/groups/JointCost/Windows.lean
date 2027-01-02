import Std

/- C329, thm:compress. Zero-based positions. Coordinates past the
   rectangle are deliberately unconstrained. -/
namespace Windows

variable {K U O E : Type} [Zero K] [Zero U] [Zero O] [Zero E]

def Edges (h l : Nat) (A : Nat → Nat → K) : Prop :=
  (∀ i, i+1 < h → A (i+1) 0 = 0) ∧
  (∀ i j, i+1 < h → j+1 < l → A (i+1) (j+1) = A i j) ∧
  (∀ i, i+1 < h → A i (l-1) = 0)

def Window (h l : Nat) (A : Nat → Nat → K) : Prop :=
  ∃ c : Nat → K, ∀ i j, i < h → j < l →
    A i j = if i ≤ j ∧ j-i+h ≤ l then c (j-i) else 0

variable {h l : Nat} {A : Nat → Nat → K}

theorem diagonal (e : Edges h l A) (i j : Nat) (hi : i < h) (hj : j < l) :
    A i j = if i ≤ j then A 0 (j-i) else 0 := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    cases j with
    | zero => simpa using e.1 i hi
    | succ j =>
      rw [e.2.1 i j hi hj, ih j (by omega) (by omega)]
      simp

theorem compress (hl : 0 < l) : Edges h l A ↔ Window h l A := by
  constructor
  · intro e
    refine ⟨A 0, ?_⟩
    intro i j hi hj
    rw [diagonal e i j hi hj]
    by_cases ij : i ≤ j
    · rw [ite_eq_left ij]
      by_cases fits : j-i+h ≤ l
      · rw [ite_eq_left ⟨ij, fits⟩]
      · rw [ite_eq_right (by omega)]
        have last := e.2.2 (l-1-(j-i)) (by omega)
        rw [diagonal e _ _ (by omega) (by omega), ite_eq_left (by omega),
            show l-1-(l-1-(j-i)) = j-i by omega] at last
        exact last
    · simp [ij]
  · rintro ⟨c, f⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [f _ _ hi hl, ite_eq_right (by omega)]
    · intro i j hi hj
      rw [f _ _ hi hj, f i j (by omega) (by omega)]
      simp
    · intro i hi
      rw [f _ _ (by omega) (by omega), ite_eq_right (by omega)]

def Reach (S : U → U → Prop) (C : U → Prop) : Nat → U → Prop
  | 0, x => C x
  | n+1, x => ∃ y, S x y ∧ Reach S C n y

def Chain (S : U → U → Prop) (l : Nat) (a : Nat → U) : Prop :=
  0 < l ∧ S 0 (a 0) ∧ (∀ j, j+1 < l → S (a j) (a (j+1))) ∧ S (a (l-1)) 0

def Dual (S : U → U → Prop) (h : Nat) (p : Nat → U → K) : Prop :=
  (∀ i, i < h → p i 0 = 0) ∧
  (∀ i, i+1 < h → ∀ x y, S x y → p (i+1) y = p i x)

variable {S : U → U → Prop} {C : U → Prop} {a : Nat → U} {p : Nat → U → K}

theorem finiteWindow (d : Dual S h p) (q : Chain S l a) :
    Window h l (fun i j => p i (a j)) := by
  apply (compress q.1).mp
  refine ⟨?_, ?_, ?_⟩
  · exact fun i hi => (d.2 i hi _ _ q.2.1).trans (d.1 i (by omega))
  · exact fun i j hi hj => d.2 i hi _ _ (q.2.2.1 j hj)
  · exact fun i hi => (d.2 i hi _ _ q.2.2.2).symm.trans (d.1 (i+1) hi)

theorem persistentZero (c : C 0) (q : Chain S l a) (f : U → K)
    (kill : ∀ n x, Reach S C n x → f x = 0) (j : Nat) (hj : j < l) :
    f (a j) = 0 := by
  suffices Reach S C (l-j) (a j) from kill _ _ this
  generalize he : l-j = n
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [Reach]
    by_cases last : j = l-1
    · subst j
      rw [show n = 0 by omega]
      exact ⟨0, q.2.2.2, c⟩
    · exact ⟨a (j+1), q.2.2.1 j (by omega), ih (j+1) (by omega) (by omega)⟩

theorem headsOnly (d : Dual S h p) {x : U} (hx : S 0 x) (i : Nat) (hi : i+1 < h) :
    p (i+1) x = 0 := (d.2 i hi _ _ hx).trans (d.1 i (by omega))

theorem triangular (d : Dual S h p) {b : Nat → U} (hb : S 0 (b 0))
    (steps : ∀ j, j+1 < l → S (b j) (b (j+1))) (i j : Nat)
    (hi : i < h) (hj : j < l) (ij : j ≤ i) :
    p i (b j) = if i = j then p 0 (b 0) else 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simpa using headsOnly d hb i hi
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [d.2 i hi _ _ (steps j hj), ih i (by omega) (by omega) (by omega)]
      simp

/- The linear algebra input below is extension of a partial linear
   functional with prescribed zero subspace, not a choice of dual
   recurrence. We prove compatibility and uniqueness before extension. -/
section Recursion
variable [Sub U] [Sub K] [Mul K] (act : K → U → U)

def Linear (f : U → K) : Prop :=
  f 0 = 0 ∧ (∀ x y, f (x-y) = f x - f y) ∧ (∀ t x, f (act t x) = t * f x)

def Extension (H : Nat → U → Prop) : Prop :=
  ∀ (n : Nat) (G : U → K → Prop), G 0 0 →
    (∀ b y b' y', G b y → G b' y' → G (b-b') (y-y')) →
    (∀ t b y, G b y → G (act t b) (t*y)) →
    (∀ b y y', G b y → G b y' → y = y') →
    (∀ b y, G b y → H n b → y = 0) →
    ∃ g : U → K, Linear act g ∧ (∀ b y, G b y → g b = y) ∧
      (∀ b, H n b → g b = 0)

theorem constructDual
    (c : C 0) (s : S 0 0)
    (sub0 : ∀ x : U, x-x = 0) (cancel : ∀ y z : K, y-z = 0 → y = z)
    (subS : ∀ a b x y, S a b → S x y → S (a-x) (b-y))
    (mulS : ∀ t a b, S a b → S (act t a) (act t b))
    (ext : Extension act (Reach S C)) (n : Nat) (f : U → K)
    (lin : Linear act f) (kill : ∀ x, Reach S C n x → f x = 0) :
    ∃ p : Nat → U → K, p 0 = f ∧ Dual S (n+1) p ∧
      ∀ i, i ≤ n → Linear act (p i) ∧ ∀ x, Reach S C (n-i) x → p i x = 0 := by
  have pad : ∀ m, Reach S C m 0 := by
    intro m
    induction m with
    | zero => exact c
    | succ m ih => exact ⟨0, s, ih⟩
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => f, rfl, ⟨fun _ _ => lin.1, ?_⟩, ?_⟩
    · intro i hi
      omega
    · intro i hi
      exact ⟨lin, by simpa using kill⟩
  | succ n ih =>
    let G : U → K → Prop := fun b y => ∃ a, S a b ∧ f a = y
    have zero : G 0 0 := ⟨0, s, lin.1⟩
    have sub : ∀ b y b' y', G b y → G b' y' → G (b-b') (y-y') := by
      rintro b _ b' _ ⟨a, e, rfl⟩ ⟨a', e', rfl⟩
      exact ⟨a-a', subS _ _ _ _ e e', lin.2.1 _ _⟩
    have mul : ∀ t b y, G b y → G (act t b) (t*y) := by
      rintro t b _ ⟨a, e, rfl⟩
      exact ⟨act t a, mulS _ _ _ e, lin.2.2 _ _⟩
    have vanish : ∀ b y, G b y → Reach S C n b → y = 0 := by
      rintro b _ ⟨a, e, rfl⟩ hb
      exact kill a ⟨b, e, hb⟩
    have unique : ∀ b y y', G b y → G b y' → y = y' := by
      intro b y y' u v
      apply cancel
      apply vanish _ _ (sub _ _ _ _ u v)
      rw [sub0]
      exact pad n
    obtain ⟨g, gl, agrees, gk⟩ := ext n G zero sub mul unique vanish
    obtain ⟨q, q0, d, hk⟩ := ih g gl gk
    let p : Nat → U → K := fun i => match i with
      | 0 => f
      | j+1 => q j
    refine ⟨p, rfl, ⟨?_, ?_⟩, ?_⟩
    · rintro (_ | i) hi
      · exact lin.1
      · exact d.1 i (by omega)
    · rintro (_ | i) hi x y e
      · change q 0 y = f x
        rw [q0]
        exact agrees y _ ⟨x, e, rfl⟩
      · exact d.2 i (by omega) x y e
    · rintro (_ | i) hi
      · exact ⟨lin, kill⟩
      · rw [Nat.succ_sub_succ_eq_sub]
        exact hk i (by omega)
end Recursion

/- Realization at the level of relations. Push the source along
   an injection and pull back the target along a surjection. -/

def Push (i : O → U) (L : O → O → Prop) (x y : U) : Prop :=
  ∃ a b, L a b ∧ i a = x ∧ i b = y

def Pull (p : U → E) (M : E → E → Prop) (x y : U) : Prop := M (p x) (p y)

theorem pushHeads {i : O → U} (iz : i 0 = 0) (inj : ∀ a b, i a = i b → a = b)
    (L : O → O → Prop) (x : U) :
    Push i L 0 x ↔ ∃ a, L 0 a ∧ i a = x := by
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    have eq := inj a 0 (ha.trans iz.symm)
    subst a
    exact ⟨b, hab, hb⟩
  · rintro ⟨a, ha, hax⟩
    exact ⟨0, a, ha, iz, hax⟩

theorem pushPaths {i : O → U} (iz : i 0 = 0) (inj : ∀ a b, i a = i b → a = b)
    (L : O → O → Prop) (t : Nat) (x : U) :
    Reach (Push i L) (fun u => u = 0) t x ↔
      ∃ a, Reach L (fun b => b = 0) t a ∧ i a = x := by
  induction t generalizing x with
  | zero =>
    simp only [Reach]
    constructor
    · intro e
      exact ⟨0, rfl, iz.trans e.symm⟩
    · rintro ⟨_, rfl, rfl⟩
      exact iz
  | succ t ih =>
    simp only [Reach]
    constructor
    · rintro ⟨y, ⟨a, b, ha, hx, hy⟩, hr⟩
      obtain ⟨d, hd, hd'⟩ := (ih y).mp hr
      have eq := inj b d (hy.trans hd'.symm)
      subst d
      exact ⟨a, ⟨b, ha, hd⟩, hx⟩
    · rintro ⟨a, ⟨b, hab, hb⟩, hx⟩
      exact ⟨i b, ⟨a, b, hab, hx, rfl⟩, (ih _).mpr ⟨b, hb, rfl⟩⟩

theorem pullHeads {r : U → E} (rz : r 0 = 0) (M : E → E → Prop) (x : U) :
    Pull r M 0 x ↔ M 0 (r x) := by simp only [Pull, rz]

omit [Zero U] in
theorem pullPaths {r : U → E} (sur : ∀ y, ∃ u, r u = y) (M : E → E → Prop)
    (t : Nat) (x : U) :
    Reach (Pull r M) (fun u => r u = 0) t x ↔ Reach M (fun b => b = 0) t (r x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [Reach]
    constructor
    · rintro ⟨y, hxy, hy⟩
      exact ⟨r y, hxy, (ih y).mp hy⟩
    · rintro ⟨b, hxb, hb⟩
      obtain ⟨y, rfl⟩ := sur b
      exact ⟨y, hxb, (ih y).mpr hb⟩

omit [Zero O] in
theorem overlap {i : O → U} {r : U → E} (rz : r 0 = 0)
    {F : O → E} (factor : ∀ a, r (i a) = F a)
    {L : O → O → Prop} {M : E → E → Prop} (mz : M 0 0)
    (admissible : ∀ a b, L a b → M (F a) (F b)) :
    (∀ x y, Push i L x y → Pull r M x y) ∧ (∀ x, r x = 0 → Pull r M x 0) := by
  constructor
  · rintro _ _ ⟨a, b, hab, rfl, rfl⟩
    simp only [Pull, factor]
    exact admissible a b hab
  · intro x hx
    simpa only [Pull, hx, rz] using mz

section Graph
variable {Z : Type} [Zero Z]

def graph (F : O → E) (P : O → O) (x : O) : E × O × Z := (F x, P x, 0)

def carrier (F : O → E) (x : E × O × Z) : Prop := F x.2.1 = 0

theorem graphLaws [Sub O] [Sub E] {F : O → E} {P : O → O}
    (fz : F 0 = 0) (subF : ∀ a b, F (a-b) = F a - F b)
    (subP : ∀ a b, P (a-b) = P a - P b)
    (zz : ∀ y : E, y-y = 0) (eq : ∀ a b : O, a-b = 0 ↔ a = b)
    (image : ∀ a, F (P a) = 0) (fixed : ∀ a, F a = 0 → P a = a) :
    (∀ a, carrier F (graph (Z := Z) F P a)) ∧
    (∀ a b, graph (Z := Z) F P a = graph F P b → a = b) ∧
    (∀ a, (graph (Z := Z) F P a).1 = F a) ∧
    (∀ y : E, ∃ u : E × O × Z, carrier F u ∧ u.1 = y) := by
  refine ⟨image, ?_, fun _ => rfl, fun y => ⟨(y,0,0), fz, rfl⟩⟩
  intro a b hab
  have hF : F a = F b := congrArg Prod.fst hab
  have hP : P a = P b := congrArg (fun u => u.2.1) hab
  have hz : F (a-b) = 0 := by rw [subF, hF, zz]
  apply (eq _ _).mp
  rw [← fixed _ hz, subP, eq]
  exact hP

/- Use the subtype, not the entire ambient product, for the middle space. -/
theorem graphFactor [Sub O] [Sub E] {F : O → E} {P : O → O}
    (fz : F 0 = 0) (subF : ∀ a b, F (a-b) = F a - F b)
    (subP : ∀ a b, P (a-b) = P a - P b)
    (zz : ∀ y : E, y-y = 0) (eq : ∀ a b : O, a-b = 0 ↔ a = b)
    (image : ∀ a, F (P a) = 0) (fixed : ∀ a, F a = 0 → P a = a) :
    let D := {u : E × O × Z // carrier F u}
    letI : Zero D := ⟨⟨(0,0,0), fz⟩⟩
    ∃ (i : O → D) (r : D → E), i 0 = 0 ∧ r 0 = 0 ∧
      (∀ a b, i a = i b → a = b) ∧ (∀ y, ∃ x, r x = y) ∧ ∀ a, r (i a) = F a := by
  obtain ⟨inD, inj, fact, sur⟩ := graphLaws (Z := Z) fz subF subP zz eq image fixed
  refine ⟨fun a => ⟨graph F P a, inD a⟩, fun u => u.val.1, ?_, rfl, ?_, ?_, fact⟩
  · apply Subtype.ext
    change (F 0, P 0, (0 : Z)) = (0, 0, 0)
    rw [fz, fixed _ fz]
  · exact fun a b e => inj a b (congrArg Subtype.val e)
  · intro y
    obtain ⟨u, hu, hy⟩ := sur y
    exact ⟨⟨u, hu⟩, hy⟩

end Graph

/- Elementary finite string, modeled by unrestricted coordinate functions
   modulo the ignored tail: reaching the zero rectangle means the entire
   retained prefix vanishes. -/

def Shift (h : Nat) (x y : Nat → K) : Prop := ∀ i, i+1 < h → y (i+1) = x i

def Null (h : Nat) (x : Nat → K) : Prop := ∀ i, i < h → x i = 0

theorem suffix (h t : Nat) (x : Nat → K) :
    Reach (Shift h) (Null h) t x ↔ Null (h-t) x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Reach]
    constructor
    · rintro ⟨y, he, hy⟩ i hi
      rw [← he i (by omega)]
      exact (ih y).mp hy (i+1) (by omega)
    · intro hx
      let y : Nat → K := fun j => match j with
        | 0 => 0
        | i+1 => x i
      refine ⟨y, fun _ _ => rfl, (ih y).mpr ?_⟩
      rintro (_ | i) hi
      · rfl
      · exact hx i (by omega)

theorem isolated (t : Nat) (x : K) :
    Reach (fun a (_ : K) => a = 0) (fun a => a = 0) t x ↔ x = 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Reach]
    exact ⟨fun ⟨_, h0, _⟩ => h0, fun h0 => ⟨0, h0, (ih 0).mpr rfl⟩⟩

/- Odd injectivity after grouping the coefficients by position. For a
   fixed combination, b j r is its level-j contribution moved back r
   steps. The hypothesis detect is independence of its possible heads
   modulo the j-step space, from the adapted basis. -/
section Odd
variable [Add U]

def backSum (b : Nat → Nat → U) (r : Nat) : Nat → U
  | 0 => 0
  | n+1 => backSum b r n + b n r

theorem oddIndependence (b : Nat → Nat → U) (v : Nat → K) (n : Nat)
    (addZero : ∀ x : U, x + 0 = x) (zeroAdd : ∀ x : U, 0 + x = x)
    (sz : S 0 0) (addS : ∀ x y a b, S x y → S a b → S (x+a) (y+b))
    (step : ∀ j r, j < n → S (b j (r+1)) (b j r))
    (pad : ∀ j r, j < n → j < r → b j r = 0)
    (detect : ∀ j, j < n → Reach S (fun u => u = 0) j (b j j) → v j = 0)
    (empty : ∀ j, j < n → v j = 0 → b j 0 = 0)
    (vanish : backSum b 0 n = 0) : ∀ j, j < n → v j = 0 := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    have edge : ∀ m r, m ≤ n+1 → S (backSum b (r+1) m) (backSum b r m) := by
      intro m
      induction m with
      | zero => exact fun _ _ => sz
      | succ m hm =>
        intro r h
        exact addS _ _ _ _ (hm r (by omega)) (step m r (by omega))
    have path : ∀ r, Reach S (fun u => u = 0) r (backSum b r (n+1)) := by
      intro r
      induction r with
      | zero => exact vanish
      | succ r hr => exact ⟨_, edge (n+1) r (by omega), hr⟩
    have pre : ∀ m, m ≤ n → backSum b n m = 0 := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m hm =>
        intro h
        rw [backSum, pad m n (by omega) (by omega), addZero, hm (by omega)]
    have hn := path n
    rw [backSum, pre n (by omega), zeroAdd] at hn
    have vn := detect n (by omega) hn
    rw [backSum, empty n (by omega) vn, addZero] at vanish
    intro j hj
    by_cases last : j = n
    · exact last.symm ▸ vn
    · exact ih (fun k r h => step k r (by omega)) (fun k r h => pad k r (by omega))
        (fun k h => detect k (by omega)) (fun k h => empty k (by omega)) vanish j (by omega)
end Odd

/- Triangular surjectivity grouped by levels. Lift a block of prescribed
   coefficients at a time, from the highest occupied level down. -/
theorem triangularSurjection [Add U] [Sub E] {V : Type} [Zero V]
    (r : U → E) (rz : r 0 = 0) (translate : ∀ x y z, r x = y - r z → r (x+z) = y)
    (coord : Nat → E → V) (h : Nat)
    (separate : ∀ y, (∀ j, j < h → coord j y = 0) → y = 0)
    (diff : ∀ j y z, coord j y = coord j z → coord j (y-z) = 0)
    (lift : ∀ i, i < h → ∀ y, ∃ z, coord i (r z) = coord i y ∧
      ∀ j, i < j → j < h → coord j (r z) = 0) :
    ∀ y, ∃ x, r x = y := by
  suffices ∀ n, n ≤ h → ∀ y, (∀ j, n ≤ j → j < h → coord j y = 0) → ∃ x, r x = y by
    exact fun y => this h (by omega) y (by intro j hj h'; omega)
  intro n
  induction n with
  | zero =>
    intro _ y hy
    exact ⟨0, rz.trans (separate y (fun j hj => hy j (by omega) hj)).symm⟩
  | succ n ih =>
    intro hn y hy
    obtain ⟨z, head, later⟩ := lift n (by omega) y
    have residual : ∀ j, n ≤ j → j < h → coord j (y-r z) = 0 := by
      intro j hj h'
      apply diff
      by_cases e : j = n
      · subst j
        exact head.symm
      · rw [hy j (by omega) h', later j (by omega) h']
    obtain ⟨x, hx⟩ := ih (by omega) _ residual
    exact ⟨x+z, translate _ _ _ hx⟩

end Windows

#print axioms Windows.Edges
#print axioms Windows.Window
#print axioms Windows.diagonal
#print axioms Windows.compress
#print axioms Windows.Reach
#print axioms Windows.Chain
#print axioms Windows.Dual
#print axioms Windows.finiteWindow
#print axioms Windows.persistentZero
#print axioms Windows.headsOnly
#print axioms Windows.triangular
#print axioms Windows.Linear
#print axioms Windows.Extension
#print axioms Windows.constructDual
#print axioms Windows.Push
#print axioms Windows.Pull
#print axioms Windows.pushHeads
#print axioms Windows.pushPaths
#print axioms Windows.pullHeads
#print axioms Windows.pullPaths
#print axioms Windows.overlap
#print axioms Windows.graph
#print axioms Windows.carrier
#print axioms Windows.graphLaws
#print axioms Windows.graphFactor
#print axioms Windows.Shift
#print axioms Windows.Null
#print axioms Windows.suffix
#print axioms Windows.isolated
#print axioms Windows.backSum
#print axioms Windows.oddIndependence
#print axioms Windows.triangularSurjection
