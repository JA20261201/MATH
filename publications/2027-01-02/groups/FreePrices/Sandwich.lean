import Std

/- A coordinate-free part of the lattice test. The two types represent
   the ambient lattice M and the smaller lattice A. Multiplication by t
   is T and t respectively. We only ask for the identities used below.
   Existence of the Smith factorization, finite-dimensional rank counts
   and group cohomology are not part of this certificate. -/
namespace Sandwich

variable {A B M : Type}

def it (u : A → A) : Nat → A → A
  | 0, a => a
  | j+1, a => u (it u j a)

def Deep (t : A → A) (x : Nat) (a : A) : Prop :=
  ∃ b, it t x b = a

theorem add (u : A → A) (i j : Nat) (a : A) :
    it u (i+j) a = it u i (it u j a) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add, it, ih, it]

theorem commute {t : A → A} {T : B → B} (F : A → B)
    (h : ∀ a, F (t a) = T (F a)) (i : Nat) (a : A) :
    F (it t i a) = it T i (F a) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [it, h, ih, it]

theorem commuteIt {u t : A → A} (h : ∀ a, u (t a) = t (u a)) (n : Nat) (a : A) :
    it u n (t a) = t (it u n a) :=
  (commute t (fun z => (h z).symm) n a).symm

theorem cancel {t : A → A} (h : ∀ a b, t a = t b → a = b)
    (n : Nat) {a b : A} (e : it t n a = it t n b) : a = b := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (h _ _ e)

theorem strip {t : A → A} (h : ∀ a b, t a = t b → a = b)
    (i j : Nat) (a : A) : Deep t (i+j) (it t i a) ↔ Deep t j a := by
  constructor
  · rintro ⟨b,hb⟩
    rw [add] at hb
    exact ⟨b,cancel h i hb⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,add t i j b⟩

/- The reduced kernel of H modulo t^(x+1) is zero. -/
def Primitive (t H : A → A) (x : Nat) : Prop :=
  ∀ a, Deep t (x+1) (H a) → Deep t 1 a

def Covers (t H : A → A) (x : Nat) : Prop :=
  ∀ a, ∃ b, H b = it t x a

theorem down {t H : A → A} {x y : Nat}
    (ht : ∀ a b, t a = t b → a = b)
    (hh : ∀ a, H (t a) = t (H a))
    (hp : Primitive t H x)
    (hb : Covers t H (x+y)) : Covers t H x := by
  induction y with
  | zero => exact hb
  | succ y ih =>
    apply ih
    intro a
    obtain ⟨b,e⟩ := hb a
    rw [← Nat.add_assoc] at e
    have db : Deep t (x+1) (H b) := by
      rw [e, show x+y+1=x+1+y by omega, add]
      exact ⟨_,rfl⟩
    obtain ⟨c,rfl⟩ := hp b db
    change H (t c) = t (it t (x+y) a) at e
    rw [hh] at e
    exact ⟨c,ht _ _ e⟩

theorem up {t H : A → A} {x : Nat}
    (hi : ∀ a b, H a = H b → a = b)
    (hh : ∀ a, H (t a) = t (H a))
    (hc : Covers t H x) : Primitive t H x := by
  rintro a ⟨b,e⟩
  obtain ⟨c,hc'⟩ := hc b
  refine ⟨c,hi _ _ ?_⟩
  change H (t c) = H a
  rw [hh,hc']
  exact e

structure Split (M A : Type) where
  T : M → M
  t : A → A
  F : A → M
  R : M → A
  V : M → A
  P : A → A
  inj : ∀ a b, T a = T b → a = b
  left : ∀ a, R (F a) = a
  onto : ∀ a, ∃ b, V b = a
  fT : ∀ a, F (t a) = T (F a)
  rT : ∀ a, R (T a) = t (R a)
  vT : ∀ a, V (T a) = t (V a)
  pT : ∀ a, P (t a) = t (P a)

variable (S : Split M A)

def C (a : A) : A := S.V (S.F a)
def L (a : A) : A := S.P (C S a)
def D (v : M) : M := S.T (S.F (S.P (S.V v)))
def H (j : Nat) (a : A) : A := it (L S) j (S.P a)

theorem smallInj (a b : A) (e : S.t a = S.t b) : a = b := by
  have h := congrArg S.F e
  rw [S.fT,S.fT] at h
  have h' := congrArg S.R (S.inj _ _ h)
  rwa [S.left,S.left] at h'

theorem leftDeep (j : Nat) (a : A) :
    Deep S.T j (S.F a) ↔ Deep S.t j a := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨S.R v, by rw [← commute S.R S.rT,h,S.left]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨S.F b,(commute S.F S.fT j b).symm⟩

theorem inside (a : A) : ∃ b, S.P b = L S a := ⟨C S a,rfl⟩

theorem lT (a : A) : L S (S.t a) = S.t (L S a) := by
  unfold L C
  rw [S.fT,S.vT,S.pT]

theorem hT (j : Nat) (a : A) : H S j (S.t a) = S.t (H S j a) := by
  unfold H
  rw [S.pT,commuteIt (lT S)]

theorem dT (v : M) : D S (S.T v) = S.T (D S v) := by
  unfold D
  rw [S.vT,S.pT,S.fT]

theorem power (j : Nat) (v : M) :
    it (D S) (j+1) v = it S.T (j+1) (S.F (H S j (S.V v))) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [it,ih,commute (D S) (dT S)]
    rw [add S.T (j+1) 1]
    rfl

theorem test (j x : Nat) (v : M) :
    Deep S.T (j+1+x) (it (D S) (j+1) v) ↔ Deep S.t x (H S j (S.V v)) := by
  rw [power,strip S.inj,leftDeep]

def Upper (j x : Nat) : Prop := ∀ a, Deep S.t x (H S (j+1) a)
def Lower (j x : Nat) : Prop := Covers S.t (H S j) x
def Vanish (j x : Nat) : Prop :=
  ∀ v, Deep S.T (j+2+x) (it (D S) (j+2) v)
def Detect (j x : Nat) : Prop :=
  ∀ v, Deep S.T (j+2+x) (it (D S) (j+1) v) → Deep S.t 1 (S.V v)

theorem upperIff (j x : Nat) : Vanish S j x ↔ Upper S j x := by
  constructor
  · intro h a
    obtain ⟨v,rfl⟩ := S.onto a
    exact (test S (j+1) x v).mp (h v)
  · exact fun h v => (test S (j+1) x v).mpr (h (S.V v))

theorem detectIff (j x : Nat) : Detect S j x ↔ Primitive S.t (H S j) x := by
  unfold Detect
  rw [show j+2+x=j+1+(x+1) by omega]
  constructor
  · intro h a
    obtain ⟨v,rfl⟩ := S.onto a
    exact fun ha => h v ((test S j (x+1) v).mpr ha)
  · exact fun h v hv => h (S.V v) ((test S j (x+1) v).mp hv)

/- j=r-2, x=s-r. The two auxiliary hypotheses hold for an operator
   invertible over the fraction field: injectivity and a bound on the
   exponent of its cokernel. -/
theorem sandwichIff {j x y : Nat}
    (hi : ∀ a b, H S j a = H S j b → a = b)
    (hb : Covers S.t (H S j) (x+y)) :
    Vanish S j x ∧ Detect S j x ↔ Upper S j x ∧ Lower S j x := by
  rw [upperIff,detectIff]
  exact and_congr_right fun _ =>
    ⟨fun h => down (smallInj S) (hT S j) h hb, up hi (hT S j)⟩

theorem firstDetect {j x : Nat} (hd : Detect S j x) (v : M)
    (hv : Deep S.T (j+2+x) (D S v)) : Deep S.t 1 (S.V v) := by
  obtain ⟨a,ha⟩ := hv
  apply hd
  refine ⟨it (D S) j a,?_⟩
  rw [← commute (it (D S) j) (commuteIt (dT S) j),ha]
  exact (add (D S) j 1 v).symm

/- Compress the obstruction itself, not just the vanishing criterion. -/
theorem factor {j x : Nat} {J : A → A}
    (hJ : ∀ a, it S.t x (J a) = H S (j+1) a) (v : M) :
    it S.T (j+2+x) (S.F (J (S.V v))) = it (D S) (j+2) v := by
  rw [power,add S.T (j+2) x,← commute S.F S.fT,hJ]

theorem upperFactor {j x : Nat} (hu : Upper S j x) :
    ∃ J : A → A, (∀ a, it S.t x (J a) = H S (j+1) a) ∧
      ∀ v, it S.T (j+2+x) (S.F (J (S.V v))) = it (D S) (j+2) v := by
  let J := fun a => Classical.choose (hu a)
  have e : ∀ a, it S.t x (J a) = H S (j+1) a :=
    fun a => Classical.choose_spec (hu a)
  exact ⟨J,e,factor S e⟩

theorem rankTest {j x : Nat} {J : A → A} {K : M → M}
    (hJ : ∀ a, it S.t x (J a) = H S (j+1) a)
    (hK : ∀ v, it S.T (j+2+x) (K v) = it (D S) (j+2) v)
    (v : M) : Deep S.T 1 (K v) ↔ Deep S.t 1 (J (S.V v)) := by
  have e := cancel S.inj (j+2+x) ((hK v).trans (factor S hJ v).symm)
  rw [e,leftDeep]


/- An arbitrary lift of a reduced kernel class need not be killed by
   the same power. We build another lift by subtracting a multiple of T.
   Here and below j=r-2, x=s-r. -/
section Residues

variable [Sub M] [Sub A] [Zero M] [Zero A]

structure Residue : Prop where
  tZero : S.T 0 = 0
  fZero : S.F 0 = 0
  pZero : S.P 0 = 0
  vZero : S.V 0 = 0
  subV : ∀ u v, S.V (u-v) = S.V u - S.V v
  subSelf : ∀ a : A, a - a = 0
  undo : ∀ a b : M, a - (a-b) = b
  subT : ∀ a b, S.t (a-b) = S.t a - S.t b
  recover : ∀ a b : A, (a-b) - (0-b) = a
  smallZero : S.t 0 = 0

def W (s i : Nat) (v : M) : Prop :=
  ∃ u, Deep S.T 1 (v-u) ∧ Deep S.T s (it (D S) i u)

variable {S} (Z : Residue S)
include Z

theorem correct (v : M) (hv : Deep S.t 1 (S.V v)) :
    ∃ u, Deep S.T 1 (v-u) ∧ S.V u = 0 := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,rfl⟩ := S.onto a
  change S.t (S.V b) = S.V v at ha
  refine ⟨v - S.T b, ⟨b, (Z.undo v (S.T b)).symm⟩, ?_⟩
  rw [Z.subV,S.vT,ha,Z.subSelf]

theorem residueLift {v u : M} (h : Deep S.T 1 (v-u))
    (hu : Deep S.t 1 (S.V u)) : Deep S.t 1 (S.V v) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨a,ha⟩ := hu
  have e := congrArg S.V hb
  change S.V (S.T b) = S.V (v-u) at e
  rw [S.vT,Z.subV] at e
  change S.t a = S.V u at ha
  refine ⟨S.V b - (0 - a), ?_⟩
  change S.t (S.V b - (0 - a)) = S.V v
  rw [Z.subT,Z.subT,ha,e,Z.smallZero,Z.recover]

theorem zeroDepth (s : Nat) : Deep S.T s 0 := by
  refine ⟨0,?_⟩
  induction s with
  | zero => rfl
  | succ s ih => rw [it,ih,Z.tZero]

theorem kill {u : M} (hu : S.V u = 0) (j : Nat) : it (D S) (j+1) u = 0 := by
  induction j with
  | zero =>
    change S.T (S.F (S.P (S.V u))) = 0
    rw [hu,Z.pZero,Z.fZero,Z.tZero]
  | succ j ih =>
    rw [it,ih]
    unfold D
    rw [Z.vZero,Z.pZero,Z.fZero,Z.tZero]

theorem reducedIff {s i : Nat} (v : M)
    (detect : ∀ u, Deep S.T s (it (D S) (i+1) u) → Deep S.t 1 (S.V u)) :
    W S s (i+1) v ↔ Deep S.t 1 (S.V v) := by
  constructor
  · rintro ⟨u,hu,hk⟩
    exact residueLift Z hu (detect u hk)
  · intro hv
    obtain ⟨u,hu,e⟩ := correct Z v hv
    exact ⟨u,hu,by rw [kill Z e]; exact zeroDepth Z s⟩

theorem bothKernels {j x : Nat} (hd : Detect S j x) (v : M) :
    (W S (j+2+x) 1 v ↔ Deep S.t 1 (S.V v)) ∧
    (W S (j+2+x) (j+1) v ↔ Deep S.t 1 (S.V v)) :=
  ⟨reducedIff Z v (firstDetect S hd), reducedIff Z v hd⟩

end Residues

end Sandwich
#print axioms Sandwich.it
#print axioms Sandwich.Deep
#print axioms Sandwich.add
#print axioms Sandwich.commute
#print axioms Sandwich.commuteIt
#print axioms Sandwich.cancel
#print axioms Sandwich.strip
#print axioms Sandwich.Primitive
#print axioms Sandwich.Covers
#print axioms Sandwich.down
#print axioms Sandwich.up
#print axioms Sandwich.C
#print axioms Sandwich.L
#print axioms Sandwich.D
#print axioms Sandwich.H
#print axioms Sandwich.smallInj
#print axioms Sandwich.leftDeep
#print axioms Sandwich.inside
#print axioms Sandwich.lT
#print axioms Sandwich.hT
#print axioms Sandwich.dT
#print axioms Sandwich.power
#print axioms Sandwich.test
#print axioms Sandwich.Upper
#print axioms Sandwich.Lower
#print axioms Sandwich.Vanish
#print axioms Sandwich.Detect
#print axioms Sandwich.upperIff
#print axioms Sandwich.detectIff
#print axioms Sandwich.sandwichIff
#print axioms Sandwich.firstDetect
#print axioms Sandwich.factor
#print axioms Sandwich.upperFactor
#print axioms Sandwich.rankTest
#print axioms Sandwich.W
#print axioms Sandwich.correct
#print axioms Sandwich.residueLift
#print axioms Sandwich.zeroDepth
#print axioms Sandwich.kill
#print axioms Sandwich.reducedIff
#print axioms Sandwich.bothKernels
