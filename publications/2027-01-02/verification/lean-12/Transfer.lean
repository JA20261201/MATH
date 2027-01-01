import Std

/-!
# Algebraic alignment at one stage of a Sylow assembly

Source: "Separating finite covers: algebraic rigidity and Sylow assembly
of continuous configurations", Lemma "Simultaneous component alignment".

This file proves the additive algebra used to align lift classes at one
positive-degree obstruction stage. The geometric identification of these
groups, the classical restriction/corestriction identities, and the
existence/convergence of a relative Postnikov tower are NOT formalized here.

The inputs are abstract integer modules, linear maps, transfer identities,
annihilators and explicit integer inverse/Bezout relations. We construct
the invariant coset representatives, the simultaneous global class, and
prove joint zero-detection. No finiteness of the additive groups is assumed.
-/

namespace SylowAlignment

universe u v w z

/-- An abelian group with its integer scalar action, presented by its laws. -/
structure ZModule (A : Type u) where
  zero : A
  add : A → A → A
  smul : Int → A → A
  addAssoc : ∀ a b c, add (add a b) c = add a (add b c)
  addComm : ∀ a b, add a b = add b a
  zeroAdd : ∀ a, add zero a = a
  addSmul : ∀ m n a, smul (m + n) a = add (smul m a) (smul n a)
  mulSmul : ∀ m n a, smul (m * n) a = smul m (smul n a)
  smulAdd : ∀ m a b, smul m (add a b) = add (smul m a) (smul m b)
  smulZero : ∀ m, smul m zero = zero
  zeroSmul : ∀ a, smul 0 a = zero
  oneSmul : ∀ a, smul 1 a = a

structure ZLinearMap {A : Type u} {B : Type v}
    (M : ZModule A) (N : ZModule B) where
  toFun : A → B
  mapZero : toFun M.zero = N.zero
  mapAdd : ∀ a b, toFun (M.add a b) = N.add (toFun a) (toFun b)
  mapSmul : ∀ m a, toFun (M.smul m a) = N.smul m (toFun a)

def sumOver {A : Type u} {I : Type v} (M : ZModule A) :
    List I → (I → A) → A
  | [], _ => M.zero
  | i :: xs, f => M.add (f i) (sumOver M xs f)

def intSum {I : Type u} : List I → (I → Int) → Int
  | [], _ => 0
  | i :: xs, f => f i + intSum xs f

theorem addZero {A : Type u} (M : ZModule A) (a : A) :
    M.add a M.zero = a := by
  rw [M.addComm, M.zeroAdd]

theorem addReorder {A : Type u} (M : ZModule A) (a b c d : A) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  calc
    _ = M.add a (M.add b (M.add c d)) := M.addAssoc a b (M.add c d)
    _ = M.add a (M.add (M.add b c) d) := by rw [M.addAssoc b c d]
    _ = M.add a (M.add (M.add c b) d) := by rw [M.addComm b c]
    _ = M.add a (M.add c (M.add b d)) := by rw [M.addAssoc c b d]
    _ = _ := (M.addAssoc a c (M.add b d)).symm

theorem mapSumOver {A : Type u} {B : Type v} {I : Type w}
    {M : ZModule A} {N : ZModule B} (f : ZLinearMap M N)
    (xs : List I) (g : I → A) :
    f.toFun (sumOver M xs g) = sumOver N xs (fun i => f.toFun (g i)) := by
  induction xs with
  | nil => exact f.mapZero
  | cons i xs ih =>
    change f.toFun (M.add (g i) (sumOver M xs g)) =
      N.add (f.toFun (g i)) (sumOver N xs (fun j => f.toFun (g j)))
    rw [f.mapAdd, ih]

theorem sumOverZero {A : Type u} {I : Type v} (M : ZModule A)
    (xs : List I) (f : I → A)
    (hz : ∀ i, i ∈ xs → f i = M.zero) :
    sumOver M xs f = M.zero := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi : f i = M.zero := hz i (by simp)
    have ht : ∀ j, j ∈ xs → f j = M.zero := by
      intro j hj
      exact hz j (by simp [hj])
    change M.add (f i) (sumOver M xs f) = M.zero
    rw [hi, ih ht, M.zeroAdd]

theorem sumOverSingle {A : Type u} {I : Type v} (M : ZModule A)
    (xs : List I) (f : I → A) (j : I)
    (hm : j ∈ xs) (hn : xs.Nodup)
    (hz : ∀ i, i ≠ j → f i = M.zero) :
    sumOver M xs f = f j := by
  induction xs with
  | nil => simp at hm
  | cons i xs ih =>
    have hnd := List.nodup_cons.mp hn
    by_cases hij : i = j
    · subst i
      have htail : sumOver M xs f = M.zero := by
        apply sumOverZero
        intro k hk
        apply hz
        intro h
        subst k
        exact hnd.1 hk
      change M.add (f j) (sumOver M xs f) = f j
      rw [htail, addZero]
    · have hm' : j ∈ xs := by
        rcases List.mem_cons.mp hm with heq | hmem
        · exact False.elim (hij heq.symm)
        · exact hmem
      change M.add (f i) (sumOver M xs f) = f j
      rw [hz i hij, ih hm' hnd.2, M.zeroAdd]

theorem sumOverAdd {A : Type u} {I : Type v} (M : ZModule A)
    (xs : List I) (f g : I → A) :
    sumOver M xs (fun i => M.add (f i) (g i)) =
      M.add (sumOver M xs f) (sumOver M xs g) := by
  induction xs with
  | nil =>
    change M.zero = M.add M.zero M.zero
    exact (M.zeroAdd M.zero).symm
  | cons i xs ih =>
    change M.add (M.add (f i) (g i)) (sumOver M xs (fun i => M.add (f i) (g i))) =
      M.add (M.add (f i) (sumOver M xs f)) (M.add (g i) (sumOver M xs g))
    rw [ih, addReorder]

theorem sumOverSmul {A : Type u} {I : Type v} (M : ZModule A)
    (xs : List I) (f : I → Int) (a : A) :
    M.smul (intSum xs f) a = sumOver M xs (fun i => M.smul (f i) a) := by
  induction xs with
  | nil => exact M.zeroSmul a
  | cons i xs ih =>
    change M.smul (f i + intSum xs f) a =
      M.add (M.smul (f i) a) (sumOver M xs (fun j => M.smul (f j) a))
    rw [M.addSmul, ih]

theorem sumOverConst {A : Type u} {I : Type v} (M : ZModule A)
    (xs : List I) (a : A) :
    sumOver M xs (fun _ => a) = M.smul (intSum xs (fun _ => 1)) a := by
  induction xs with
  | nil => exact (M.zeroSmul a).symm
  | cons i xs ih =>
    change M.add a (sumOver M xs (fun _ => a)) =
      M.smul (1 + intSum xs (fun _ => 1)) a
    rw [ih, M.addSmul, M.oneSmul]

theorem sumOverMap {A : Type u} {I : Type v} {J : Type w}
    (M : ZModule A) (xs : List I) (f : I → J) (g : J → A) :
    sumOver M (xs.map f) g = sumOver M xs (fun i => g (f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change M.add (g (f i)) (sumOver M (xs.map f) g) =
      M.add (g (f i)) (sumOver M xs (fun j => g (f j)))
    rw [ih]

theorem sumOverPerm {A : Type u} {I : Type v} (M : ZModule A)
    {xs ys : List I} (h : xs.Perm ys) (f : I → A) :
    sumOver M xs f = sumOver M ys f := by
  induction h with
  | nil => rfl
  | cons i h ih =>
    simp only [sumOver, ih]
  | swap i j xs =>
    simp only [sumOver]
    rw [← M.addAssoc, M.addComm (f j) (f i), M.addAssoc]
  | trans h1 h2 ih1 ih2 =>
    exact ih1.trans ih2

/-- Explicit prime-to-annihilator inverse, from a modular integer certificate. -/
theorem inverseOnKilled {A : Type u} (M : ZModule A)
    (a : A) (e m inv correction : Int)
    (hkill : M.smul e a = M.zero)
    (hinv : inv * m = 1 + correction * e) :
    M.smul inv (M.smul m a) = a := by
  calc
    _ = M.smul (inv * m) a := (M.mulSmul inv m a).symm
    _ = M.smul (1 + correction * e) a := by rw [hinv]
    _ = M.add (M.smul 1 a) (M.smul (correction * e) a) := M.addSmul _ _ _
    _ = a := by rw [M.oneSmul, M.mulSmul, hkill, M.smulZero, addZero]

/-- Data for an invariant coset in one local obstruction group.
The permutation list models left multiplication of a finite complement.
The predicate J is an additive subgroup through its closure laws; the
delta fields express coset invariance, not an invariant representative. -/
structure AverageData {A : Type u} (M : ZModule A) where
  Q : Type v
  elements : List Q
  act : Q → ZLinearMap M M
  translate : Q → Q → Q
  perm : ∀ q, (elements.map (translate q)).Perm elements
  actionLaw : ∀ q h a, (act q).toFun ((act h).toFun a) =
    (act (translate q h)).toFun a
  J : A → Prop
  jZero : J M.zero
  jAdd : ∀ a b, J a → J b → J (M.add a b)
  jSmul : ∀ m a, J a → J (M.smul m a)
  a : A
  delta : Q → A
  deltaIn : ∀ q, J (delta q)
  cosetLaw : ∀ q, (act q).toFun a = M.add a (delta q)
  exponent : Int
  inverse : Int
  correction : Int
  killed : M.smul exponent a = M.zero
  inverseLaw : inverse * intSum elements (fun _ => 1) =
    1 + correction * exponent

def AverageData.average {A : Type u} {M : ZModule A} (D : AverageData M) : A :=
  M.smul D.inverse (sumOver M D.elements (fun q => (D.act q).toFun D.a))

theorem sumOverSubgroup {A : Type u} {I : Type v} (M : ZModule A)
    (J : A → Prop) (jZero : J M.zero)
    (jAdd : ∀ a b, J a → J b → J (M.add a b))
    (xs : List I) (f : I → A) (hf : ∀ i, J (f i)) :
    J (sumOver M xs f) := by
  induction xs with
  | nil => exact jZero
  | cons i xs ih =>
    exact jAdd (f i) (sumOver M xs f) (hf i) ih

/-- Averaging is invariant because each translate permutes the list. -/
theorem averageInvariant {A : Type u} {M : ZModule A} (D : AverageData M)
    (q : D.Q) : (D.act q).toFun D.average = D.average := by
  unfold AverageData.average
  rw [(D.act q).mapSmul, mapSumOver]
  have hacts : (fun h => (D.act q).toFun ((D.act h).toFun D.a)) =
      (fun h => (D.act (D.translate q h)).toFun D.a) := by
    funext h
    exact D.actionLaw q h D.a
  rw [hacts, ← sumOverMap M D.elements (D.translate q)
    (fun h => (D.act h).toFun D.a)]
  rw [sumOverPerm M (D.perm q) (fun h => (D.act h).toFun D.a)]

/-- The average represents the same coset, using closure of J. -/
theorem averageSameCoset {A : Type u} {M : ZModule A} (D : AverageData M) :
    ∃ j, D.J j ∧ D.average = M.add D.a j := by
  let s := sumOver M D.elements D.delta
  have hs : D.J s := sumOverSubgroup M D.J D.jZero D.jAdd D.elements D.delta D.deltaIn
  refine ⟨M.smul D.inverse s, D.jSmul _ _ hs, ?_⟩
  have hacts : (fun q => (D.act q).toFun D.a) =
      (fun q => M.add D.a (D.delta q)) := by
    funext q
    exact D.cosetLaw q
  unfold AverageData.average
  rw [hacts, sumOverAdd, sumOverConst, M.smulAdd]
  rw [inverseOnKilled M D.a D.exponent
    (intSum D.elements (fun _ => 1)) D.inverse D.correction D.killed D.inverseLaw]

/-- The simultaneous restriction formula, with each local class already
invariant. The global class is explicitly the sum of scaled transfers. -/
theorem simultaneousLift {A : Type u} {I : Type v} {B : I → Type w}
    (M : ZModule A) (L : (i : I) → ZModule (B i))
    (xs : List I) (hn : xs.Nodup) (hall : ∀ i, i ∈ xs)
    (res : (i : I) → ZLinearMap M (L i))
    (cor : (i : I) → ZLinearMap (L i) M)
    (a : (i : I) → B i)
    (e index inv correction : I → Int)
    (hkill : ∀ i, (L i).smul (e i) (a i) = (L i).zero)
    (hinv : ∀ i, inv i * index i = 1 + correction i * e i)
    (hdiag : ∀ i, (res i).toFun ((cor i).toFun (a i)) = (L i).smul (index i) (a i))
    (hcross : ∀ i j, i ≠ j → (res j).toFun ((cor i).toFun (a i)) = (L j).zero) :
    ∃ globalClass : A, ∀ j, (res j).toFun globalClass = a j := by
  refine ⟨sumOver M xs (fun i => M.smul (inv i) ((cor i).toFun (a i))), ?_⟩
  intro j
  rw [mapSumOver]
  rw [sumOverSingle (L j) xs _ j (hall j) hn]
  · rw [(res j).mapSmul, hdiag j]
    exact inverseOnKilled (L j) (a j) (e j) (index j) (inv j) (correction j)
      (hkill j) (hinv j)
  · intro i hij
    rw [(res j).mapSmul, hcross i j hij, (L j).smulZero]

/-- Joint restriction zero-detection, using the reverse transfer identity
and an explicit Bezout relation between the Sylow indices. -/
theorem jointZeroDetection {A : Type u} {I : Type v} {B : I → Type w}
    (M : ZModule A) (L : (i : I) → ZModule (B i))
    (xs : List I)
    (res : (i : I) → ZLinearMap M (L i))
    (cor : (i : I) → ZLinearMap (L i) M)
    (index bezout : I → Int)
    (hbezout : intSum xs (fun i => bezout i * index i) = 1)
    (htransfer : ∀ i a, (cor i).toFun ((res i).toFun a) = M.smul (index i) a)
    (a : A) (hzero : ∀ i, (res i).toFun a = (L i).zero) :
    a = M.zero := by
  have hkill : ∀ i, M.smul (index i) a = M.zero := by
    intro i
    rw [← htransfer i a, hzero i, (cor i).mapZero]
  calc
    a = M.smul 1 a := (M.oneSmul a).symm
    _ = M.smul (intSum xs (fun i => bezout i * index i)) a := by rw [hbezout]
    _ = sumOver M xs (fun i => M.smul (bezout i * index i) a) := sumOverSmul M xs _ a
    _ = M.zero := by
      apply sumOverZero
      intro i hi
      rw [M.mulSmul, hkill i, M.smulZero]

/-- Main algebraic stage theorem: the local choices need only be invariant
cosets. Construct invariant representatives by averaging, then construct
one global class whose restrictions lie in all specified cosets. -/
theorem simultaneousAlignment {A : Type u} {I : Type v} {B : I → Type w}
    (M : ZModule A) (L : (i : I) → ZModule (B i))
    (D : (i : I) → AverageData.{w,z} (L i))
    (xs : List I) (hn : xs.Nodup) (hall : ∀ i, i ∈ xs)
    (res : (i : I) → ZLinearMap M (L i))
    (cor : (i : I) → ZLinearMap (L i) M)
    (index inv correction : I → Int)
    (hkill : ∀ i (a : B i), (L i).smul (D i).exponent a = (L i).zero)
    (hinv : ∀ i, inv i * index i = 1 + correction i * (D i).exponent)
    (hdiag : ∀ i (a : B i), (∀ q : (D i).Q, ((D i).act q).toFun a = a) →
      (res i).toFun ((cor i).toFun a) = (L i).smul (index i) a)
    (hcross : ∀ i j, i ≠ j → ∀ a : B i,
      (res j).toFun ((cor i).toFun a) = (L j).zero) :
    ∃ globalClass : A, ∀ i,
      (∀ q : (D i).Q, ((D i).act q).toFun ((res i).toFun globalClass) =
        (res i).toFun globalClass) ∧
      (∃ j, (D i).J j ∧ (res i).toFun globalClass = (L i).add (D i).a j) := by
  let a : (i : I) → B i := fun i => (D i).average
  have hfix : ∀ i (q : (D i).Q), ((D i).act q).toFun (a i) = a i :=
    fun i q => averageInvariant (D i) q
  obtain ⟨globalClass, hg⟩ :=
    simultaneousLift M L xs hn hall res cor a
      (fun i => (D i).exponent) index inv correction
      (fun i => hkill i (a i)) hinv
      (fun i => hdiag i (a i) (hfix i))
      (fun i j hij => hcross i j hij (a i))
  refine ⟨globalClass, ?_⟩
  intro i
  rw [hg i]
  exact ⟨hfix i, averageSameCoset (D i)⟩

/-- Compose two integer-linear maps. -/
def ZLinearMap.comp {A : Type u} {B : Type v} {C : Type w}
    {M : ZModule A} {N : ZModule B} {P : ZModule C}
    (g : ZLinearMap N P) (f : ZLinearMap M N) : ZLinearMap M P where
  toFun := fun a => g.toFun (f.toFun a)
  mapZero := by rw [f.mapZero, g.mapZero]
  mapAdd := by intro a b; rw [f.mapAdd, g.mapAdd]
  mapSmul := by intro m a; rw [f.mapSmul, g.mapSmul]

/-- Cross-prime maps vanish from the annihilator and Bezout relations,
not from an assumed cross-restriction identity. -/
theorem coprimeLinearMapZero {A : Type u} {B : Type v}
    {M : ZModule A} {N : ZModule B} (f : ZLinearMap M N)
    (a : A) (e e' b b' : Int)
    (hkill : M.smul e a = M.zero)
    (hkill' : N.smul e' (f.toFun a) = N.zero)
    (hbezout : b * e + b' * e' = 1) :
    f.toFun a = N.zero := by
  have hsource : N.smul e (f.toFun a) = N.zero := by
    rw [← f.mapSmul, hkill, f.mapZero]
  calc
    f.toFun a = N.smul 1 (f.toFun a) := (N.oneSmul _).symm
    _ = N.smul (b * e + b' * e') (f.toFun a) := by rw [hbezout]
    _ = N.add (N.smul (b * e) (f.toFun a)) (N.smul (b' * e') (f.toFun a)) :=
      N.addSmul _ _ _
    _ = N.zero := by
      rw [N.mulSmul b e, N.mulSmul b' e', hsource, hkill',
        N.smulZero, N.smulZero, N.zeroAdd]

/-- The primary-stage certificate. For distinct primes, their annihilator
orders are coprime. Thus the cross-prime terms vanish by the previous
lemma; no cross-restriction identity is required as an input. -/
theorem simultaneousPrimeAlignment {A : Type u} {I : Type v} {B : I → Type w}
    (M : ZModule A) (L : (i : I) → ZModule (B i))
    (D : (i : I) → AverageData.{w,z} (L i))
    (xs : List I) (hn : xs.Nodup) (hall : ∀ i, i ∈ xs)
    (res : (i : I) → ZLinearMap M (L i))
    (cor : (i : I) → ZLinearMap (L i) M)
    (index inv correction : I → Int)
    (hkill : ∀ i (a : B i), (L i).smul (D i).exponent a = (L i).zero)
    (hinv : ∀ i, inv i * index i = 1 + correction i * (D i).exponent)
    (hdiag : ∀ i (a : B i), (∀ q : (D i).Q, ((D i).act q).toFun a = a) →
      (res i).toFun ((cor i).toFun a) = (L i).smul (index i) a)
    (hcoprime : ∀ i j, i ≠ j → ∃ b b' : Int,
      b * (D i).exponent + b' * (D j).exponent = 1) :
    ∃ globalClass : A, ∀ i,
      (∀ q : (D i).Q, ((D i).act q).toFun ((res i).toFun globalClass) =
        (res i).toFun globalClass) ∧
      (∃ j, (D i).J j ∧ (res i).toFun globalClass = (L i).add (D i).a j) := by
  apply simultaneousAlignment M L D xs hn hall res cor index inv correction hkill hinv hdiag
  intro i j hij a
  obtain ⟨b, b', hbezout⟩ := hcoprime i j hij
  exact coprimeLinearMapZero ((res j).comp (cor i)) a
    (D i).exponent (D j).exponent b b'
    (hkill i a) (hkill j _) hbezout

#print axioms averageInvariant
#print axioms averageSameCoset
#print axioms simultaneousLift
#print axioms jointZeroDetection
#print axioms simultaneousAlignment
#print axioms coprimeLinearMapZero
#print axioms simultaneousPrimeAlignment

end SylowAlignment

/-!
# Transfer from explicit additive cocycle presentations

The following constructs the two restriction/transfer identities using
cocycles, invariant cocycles and equivariant coboundaries. The presentation
laws (including the existence of invariant representatives of global
classes) are hypotheses. This is not a construction or verification of the
presentations of any actual group cohomology, topological model or tower.
-/
namespace CocycleTransfer
open SylowAlignment

universe u v w z b q

/-- A finite translating list, encoding the finite complement. Its supplied
permutation certificate is enough for invariance of the actual trace. -/
structure TranslatingList (Q : Type q) where
  elements : List Q
  translate : Q → Q → Q
  perm : ∀ g, (elements.map (translate g)).Perm elements

def TranslatingList.index {Q : Type q} (T : TranslatingList Q) : Int :=
  intSum T.elements (fun _ => 1)

/-- The index used by trace is the actual number of listed translates. -/
theorem indexLength {Q : Type q} (T : TranslatingList Q) :
    T.index=Int.ofNat T.elements.length := by
  unfold TranslatingList.index
  have H (xs : List Q) : intSum xs (fun _=>1)=Int.ofNat xs.length := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      change 1+intSum rest (fun _=>1)=Int.ofNat (rest.length+1)
      rw [ih]
      change 1+(rest.length : Int)=((rest.length+1 : Nat) : Int)
      rw [Int.natCast_add]
      omega
  exact H T.elements

structure Action {Q : Type q} {X : Type u}
    (T : TranslatingList Q) (M : ZModule X) where
  act : Q → ZLinearMap M M
  actionLaw : ∀ g h x, (act g).toFun ((act h).toFun x) =
    (act (T.translate g h)).toFun x

def Fixed {Q : Type q} {X : Type u} {T : TranslatingList Q}
    {M : ZModule X} (D : Action T M) : Type u :=
  {x : X // ∀ g, (D.act g).toFun x=x}

/-- The invariant subtype has the inherited integer module operations. -/
def fixedModule {Q : Type q} {X : Type u} {T : TranslatingList Q}
    {M : ZModule X} (D : Action T M) : ZModule (Fixed D) where
  zero := ⟨M.zero,fun g => (D.act g).mapZero⟩
  add := fun x y => ⟨M.add x.val y.val,by
    intro g
    rw [(D.act g).mapAdd,x.property g,y.property g]⟩
  smul := fun k x => ⟨M.smul k x.val,by
    intro g
    rw [(D.act g).mapSmul,x.property g]⟩
  addAssoc := fun x y z => Subtype.ext (M.addAssoc x.val y.val z.val)
  addComm := fun x y => Subtype.ext (M.addComm x.val y.val)
  zeroAdd := fun x => Subtype.ext (M.zeroAdd x.val)
  addSmul := fun m n x => Subtype.ext (M.addSmul m n x.val)
  mulSmul := fun m n x => Subtype.ext (M.mulSmul m n x.val)
  smulAdd := fun m x y => Subtype.ext (M.smulAdd m x.val y.val)
  smulZero := fun m => Subtype.ext (M.smulZero m)
  zeroSmul := fun x => Subtype.ext (M.zeroSmul x.val)
  oneSmul := fun x => Subtype.ext (M.oneSmul x.val)

/-- Actual trace: sum over the finite supplied translating list. -/
def traceRaw {Q : Type q} {X : Type u} {T : TranslatingList Q}
    {M : ZModule X} (D : Action T M) (x : X) : X :=
  sumOver M T.elements (fun g => (D.act g).toFun x)

theorem traceInvariant {Q : Type q} {X : Type u} {T : TranslatingList Q}
    {M : ZModule X} (D : Action T M) (x : X) (g : Q) :
    (D.act g).toFun (traceRaw D x)=traceRaw D x := by
  unfold traceRaw
  rw [mapSumOver]
  have he : (fun h => (D.act g).toFun ((D.act h).toFun x)) =
      (fun h => (D.act (T.translate g h)).toFun x) := by
    funext h
    exact D.actionLaw g h x
  rw [he,← sumOverMap M T.elements (T.translate g) (fun h => (D.act h).toFun x)]
  exact sumOverPerm M (T.perm g) (fun h => (D.act h).toFun x)

/-- Linearity of trace follows from actual finite sums. -/
def trace {Q : Type q} {X : Type u} {T : TranslatingList Q}
    {M : ZModule X} (D : Action T M) : ZLinearMap M (fixedModule D) where
  toFun := fun x => ⟨traceRaw D x,traceInvariant D x⟩
  mapZero := by
    apply Subtype.ext
    change traceRaw D M.zero=M.zero
    exact sumOverZero M T.elements _ (fun g _ => (D.act g).mapZero)
  mapAdd := by
    intro x y
    apply Subtype.ext
    change traceRaw D (M.add x y)=M.add (traceRaw D x) (traceRaw D y)
    unfold traceRaw
    have he : (fun g => (D.act g).toFun (M.add x y)) =
        (fun g => M.add ((D.act g).toFun x) ((D.act g).toFun y)) := by
      funext g
      exact (D.act g).mapAdd x y
    rw [he,sumOverAdd]
  mapSmul := by
    intro k x
    apply Subtype.ext
    change traceRaw D (M.smul k x)=M.smul k (traceRaw D x)
    unfold traceRaw
    let scaleMap : ZLinearMap M M :=
      {toFun := M.smul k, mapZero := M.smulZero k,
        mapAdd := M.smulAdd k,
        mapSmul := fun m a => by
          rw [← M.mulSmul,← M.mulSmul,Int.mul_comm]}
    have hs := mapSumOver scaleMap T.elements (fun g => (D.act g).toFun x)
    change M.smul k (sumOver M T.elements (fun g => (D.act g).toFun x)) =
      sumOver M T.elements (fun g => M.smul k ((D.act g).toFun x)) at hs
    rw [hs]
    apply congrArg (sumOver M T.elements)
    funext g
    exact (D.act g).mapSmul k x

/-- An equivariant map sends fixed representatives to fixed representatives. -/
def fixedMap {Q : Type q} {X : Type u} {Y : Type v} {T : TranslatingList Q}
    {M : ZModule X} {N : ZModule Y}
    (D : Action T M) (E : Action T N)
    (f : ZLinearMap M N)
    (equiv : ∀ g x, (E.act g).toFun (f.toFun x)=f.toFun ((D.act g).toFun x)) :
    ZLinearMap (fixedModule D) (fixedModule E) where
  toFun := fun x => ⟨f.toFun x.val,by
    intro g
    rw [equiv,x.property g]⟩
  mapZero := Subtype.ext f.mapZero
  mapAdd := fun x y => Subtype.ext (f.mapAdd x.val y.val)
  mapSmul := fun k x => Subtype.ext (f.mapSmul k x.val)

/-- An equivariant map commutes with trace, including its invariant
subtype lift. In particular this applies to boundary primitives. -/
theorem traceNaturality {Q : Type q} {X : Type u} {Y : Type v} {T : TranslatingList Q}
    {M : ZModule X} {N : ZModule Y}
    (D : Action T M) (E : Action T N)
    (f : ZLinearMap M N)
    (equiv : ∀ g x, (E.act g).toFun (f.toFun x)=f.toFun ((D.act g).toFun x))
    (x : X) :
    (trace E).toFun (f.toFun x)=
      (fixedMap D E f equiv).toFun ((trace D).toFun x) := by
  apply Subtype.ext
  change traceRaw E (f.toFun x)=f.toFun (traceRaw D x)
  unfold traceRaw
  rw [mapSumOver]
  apply congrArg (sumOver N T.elements)
  funext g
  exact equiv g x

theorem traceFixed {Q : Type q} {X : Type u} {T : TranslatingList Q}
    {M : ZModule X} (D : Action T M) (x : Fixed D) :
    (trace D).toFun x.val=(fixedModule D).smul T.index x := by
  apply Subtype.ext
  change traceRaw D x.val=M.smul T.index x.val
  unfold traceRaw TranslatingList.index
  have he : (fun g => (D.act g).toFun x.val)=(fun _ => x.val) := by
    funext g
    exact x.property g
  rw [he,sumOverConst]

theorem addNeg {X : Type u} (M : ZModule X) (x : X) :
    M.add x (M.smul (-1) x)=M.zero := by
  calc
    M.add x (M.smul (-1) x)=M.add (M.smul 1 x) (M.smul (-1) x) := by
      rw [M.oneSmul]
    _ = M.smul (1+(-1)) x := (M.addSmul 1 (-1) x).symm
    _ = M.zero := by
      have he : (1:Int)+(-1)=0 := by omega
      rw [he,M.zeroSmul]

theorem eqOfAddNegZero {X : Type u} (M : ZModule X) (x y : X)
    (h : M.add x (M.smul (-1) y)=M.zero) : x=y := by
  calc
    x = M.add x M.zero := (addZero M x).symm
    _ = M.add x (M.add (M.smul (-1) y) y) := by
      rw [M.addComm (M.smul (-1) y) y,addNeg]
    _ = M.add (M.add x (M.smul (-1) y)) y := (M.addAssoc _ _ _).symm
    _ = y := by rw [h,M.zeroAdd]

/-- Additive presentation of a single local class group and its global
invariant-cocycle realization. No restriction/corestriction identities
are fields of this structure.

The global lift is a linear map from invariant cocycles, surjective
onto the global class group, killing boundaries of invariant primitives.
The local projection is surjective with kernel the actual boundary
image. Equivariance and restriction compatibility are explicit laws. -/
structure Presentation {A : Type u} {L : Type v}
    (Global : ZModule A) (Local : ZModule L) where
  Q : Type q
  Z : Type z
  B : Type b
  finite : TranslatingList Q
  cocycles : ZModule Z
  primitives : ZModule B
  zAct : Action finite cocycles
  bAct : Action finite primitives
  lAct : Action finite Local
  boundary : ZLinearMap primitives cocycles
  boundaryEquiv : ∀ g x, (zAct.act g).toFun (boundary.toFun x)=
    boundary.toFun ((bAct.act g).toFun x)
  projection : ZLinearMap cocycles Local
  projectionEquiv : ∀ g x, (lAct.act g).toFun (projection.toFun x)=
    projection.toFun ((zAct.act g).toFun x)
  projectionSurj : ∀ a, ∃ x, projection.toFun x=a
  projectionKernel : ∀ x, projection.toFun x=Local.zero ↔ ∃ y, boundary.toFun y=x
  lift : ZLinearMap (fixedModule zAct) Global
  liftBoundaryZero : ∀ y : Fixed bAct,
    lift.toFun ((fixedMap bAct zAct boundary boundaryEquiv).toFun y)=Global.zero
  liftSurj : ∀ a, ∃ x : Fixed zAct, lift.toFun x=a
  res : ZLinearMap Global Local
  restrictionCompatible : ∀ x : Fixed zAct,
    res.toFun (lift.toFun x)=projection.toFun x.val

variable {A : Type u} {L : Type v} {Global : ZModule A} {Local : ZModule L}

def Presentation.pretransfer (D : Presentation.{u,v,q,z,b} Global Local) :
    ZLinearMap D.cocycles Global :=
  D.lift.comp (trace D.zAct)

/-- Trace the boundary's primitive, not just the resulting cocycle.
The primitive becomes invariant and the resulting global class vanishes. -/
theorem pretransferBoundary (D : Presentation.{u,v,q,z,b} Global Local) (y : D.B) :
    D.pretransfer.toFun (D.boundary.toFun y)=Global.zero := by
  change D.lift.toFun ((trace D.zAct).toFun (D.boundary.toFun y))=Global.zero
  rw [traceNaturality D.bAct D.zAct D.boundary D.boundaryEquiv]
  exact D.liftBoundaryZero ((trace D.bAct).toFun y)

/-- Transfer of cocycles is constant on equal local classes. The proof
uses the actual kernel equality to find a boundary primitive, then
traces that primitive. No quotient independence law is assumed. -/
theorem pretransferDescends (D : Presentation.{u,v,q,z,b} Global Local)
    (x y : D.Z) (h : D.projection.toFun x=D.projection.toFun y) :
    D.pretransfer.toFun x=D.pretransfer.toFun y := by
  let d := D.cocycles.add x (D.cocycles.smul (-1) y)
  have hd : D.projection.toFun d=Local.zero := by
    change D.projection.toFun (D.cocycles.add x (D.cocycles.smul (-1) y))=Local.zero
    rw [D.projection.mapAdd,D.projection.mapSmul,h,addNeg]
  obtain ⟨b,hb⟩ := (D.projectionKernel d).mp hd
  have hz : D.pretransfer.toFun d=Global.zero := by
    rw [← hb]
    exact pretransferBoundary D b
  change D.pretransfer.toFun (D.cocycles.add x (D.cocycles.smul (-1) y))=Global.zero at hz
  rw [D.pretransfer.mapAdd,D.pretransfer.mapSmul] at hz
  exact eqOfAddNegZero Global _ _ hz

noncomputable def Presentation.representative (D : Presentation.{u,v,q,z,b} Global Local)
    (a : L) : D.Z := Classical.choose (D.projectionSurj a)

theorem representativeProjects (D : Presentation.{u,v,q,z,b} Global Local) (a : L) :
    D.projection.toFun (D.representative a)=a := Classical.choose_spec (D.projectionSurj a)

/-- Corestriction is explicitly formed by representative choice,
trace on cocycles and the invariant global lift. Its integer
linearity is derived from independence of representatives. -/
noncomputable def Presentation.cor (D : Presentation.{u,v,q,z,b} Global Local) :
    ZLinearMap Local Global where
  toFun := fun a => D.pretransfer.toFun (D.representative a)
  mapZero := by
    have he := pretransferDescends D (D.representative Local.zero) D.cocycles.zero
      ((representativeProjects D Local.zero).trans D.projection.mapZero.symm)
    exact he.trans D.pretransfer.mapZero
  mapAdd := by
    intro a a'
    have he := pretransferDescends D (D.representative (Local.add a a'))
      (D.cocycles.add (D.representative a) (D.representative a')) (by
        rw [representativeProjects,D.projection.mapAdd,representativeProjects,representativeProjects])
    exact he.trans (D.pretransfer.mapAdd _ _)
  mapSmul := by
    intro k a
    have he := pretransferDescends D (D.representative (Local.smul k a))
      (D.cocycles.smul k (D.representative a)) (by
        rw [representativeProjects,D.projection.mapSmul,representativeProjects])
    exact he.trans (D.pretransfer.mapSmul _ _)

theorem corOnRepresentative (D : Presentation.{u,v,q,z,b} Global Local)
    (x : D.Z) :
    D.cor.toFun (D.projection.toFun x)=D.pretransfer.toFun x := by
  change D.pretransfer.toFun (D.representative (D.projection.toFun x))=
    D.pretransfer.toFun x
  exact pretransferDescends D _ _ (representativeProjects D _)

/-- First transfer identity: restriction of the constructed
corestriction is the actual sum of translations of the local class. -/
theorem resCorNorm (D : Presentation.{u,v,q,z,b} Global Local) (a : L) :
    D.res.toFun (D.cor.toFun a)=traceRaw D.lAct a := by
  let x := D.representative a
  change D.res.toFun (D.lift.toFun ((trace D.zAct).toFun x))=traceRaw D.lAct a
  rw [D.restrictionCompatible]
  change D.projection.toFun (traceRaw D.zAct x)=traceRaw D.lAct a
  have he := traceNaturality D.zAct D.lAct D.projection D.projectionEquiv x
  have he' := congrArg Subtype.val he
  change traceRaw D.lAct (D.projection.toFun x)=D.projection.toFun (traceRaw D.zAct x) at he'
  rw [← he']
  exact congrArg (traceRaw D.lAct) (representativeProjects D a)

/-- On invariant local classes the norm is multiplication by the
finite complement index. -/
theorem resCorFixed (D : Presentation.{u,v,q,z,b} Global Local) (a : L)
    (h : ∀ g : D.Q, (D.lAct.act g).toFun a=a) :
    D.res.toFun (D.cor.toFun a)=Local.smul D.finite.index a := by
  rw [resCorNorm]
  have he := congrArg Subtype.val (traceFixed D.lAct ⟨a,h⟩)
  exact he

/-- Second transfer identity from an invariant cocycle representative
of the given global class, with no restriction/corestriction premise. -/
theorem corResIndex (D : Presentation.{u,v,q,z,b} Global Local) (a : A) :
    D.cor.toFun (D.res.toFun a)=Global.smul D.finite.index a := by
  obtain ⟨x,hx⟩ := D.liftSurj a
  rw [← hx,D.restrictionCompatible,corOnRepresentative]
  change D.lift.toFun ((trace D.zAct).toFun x.val)=
    Global.smul D.finite.index (D.lift.toFun x)
  rw [traceFixed, D.lift.mapSmul]

/-- Zero detection for a list of genuine additive cocycle presentations,
reusing the original Bezout proof with the derived reverse identity. -/
theorem jointZeroDetectionPresented {I : Type w} {B : I → Type v}
    (M : ZModule A) (L : (i : I) → ZModule (B i))
    (D : (i : I) → Presentation.{u,v,q,z,b} M (L i))
    (xs : List I) (bezout : I → Int)
    (hbezout : intSum xs (fun i => bezout i*(D i).finite.index)=1)
    (a : A) (hzero : ∀ i, (D i).res.toFun a=(L i).zero) : a=M.zero := by
  exact jointZeroDetection M L xs (fun i => (D i).res) (fun i => (D i).cor)
    (fun i => (D i).finite.index) bezout hbezout
    (fun i a => corResIndex (D i) a) a hzero

/-- Simultaneous primary alignment with transfer identities removed.
The supplied fixed-action bridge only matches the earlier averaging
action with the cocycle presentation action; it is not a transfer law. -/
theorem simultaneousPrimeAlignmentPresented {I : Type w} {B : I → Type v}
    (M : ZModule A) (L : (i : I) → ZModule (B i))
    (D : (i : I) → Presentation.{u,v,q,z,b} M (L i))
    (Avg : (i : I) → AverageData.{v,q} (L i))
    (xs : List I) (hn : xs.Nodup) (hall : ∀ i, i∈xs)
    (inv correction : I → Int)
    (hkill : ∀ i (a : B i), (L i).smul (Avg i).exponent a=(L i).zero)
    (hinv : ∀ i, inv i*(D i).finite.index=1+correction i*(Avg i).exponent)
    (hfixBridge : ∀ i (a : B i), (∀ g : (Avg i).Q, ((Avg i).act g).toFun a=a) →
      ∀ g : (D i).Q, ((D i).lAct.act g).toFun a=a)
    (hcoprime : ∀ i j, i≠j → ∃ b b' : Int,
      b*(Avg i).exponent+b'*(Avg j).exponent=1) :
    ∃ globalClass : A, ∀ i,
      (∀ g : (Avg i).Q, ((Avg i).act g).toFun ((D i).res.toFun globalClass)=
        (D i).res.toFun globalClass) ∧
      (∃ j, (Avg i).J j ∧ (D i).res.toFun globalClass=(L i).add (Avg i).a j) := by
  exact simultaneousPrimeAlignment M L Avg xs hn hall
    (fun i => (D i).res) (fun i => (D i).cor)
    (fun i => (D i).finite.index) inv correction hkill hinv
    (fun i a h => resCorFixed (D i) a (hfixBridge i a h)) hcoprime

#print axioms CocycleTransfer.indexLength
#print axioms CocycleTransfer.fixedModule
#print axioms CocycleTransfer.trace
#print axioms CocycleTransfer.fixedMap
#print axioms CocycleTransfer.Presentation.cor
#print axioms CocycleTransfer.traceInvariant
#print axioms CocycleTransfer.traceNaturality
#print axioms CocycleTransfer.traceFixed
#print axioms CocycleTransfer.addNeg
#print axioms CocycleTransfer.eqOfAddNegZero
#print axioms CocycleTransfer.pretransferBoundary
#print axioms CocycleTransfer.pretransferDescends
#print axioms CocycleTransfer.representativeProjects
#print axioms CocycleTransfer.corOnRepresentative
#print axioms CocycleTransfer.resCorNorm
#print axioms CocycleTransfer.resCorFixed
#print axioms CocycleTransfer.corResIndex
#print axioms CocycleTransfer.jointZeroDetectionPresented
#print axioms CocycleTransfer.simultaneousPrimeAlignmentPresented

end CocycleTransfer
