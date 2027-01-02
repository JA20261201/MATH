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

/-!
# Positive homogeneous degree annihilation

The additive cocycle transfer identities above are now supplemented by
an explicit contracting primitive on homogeneous lists. A finite orbit
list, equivariance, a cocycle law in the stated degree, and the ordinary
presentation of cohomology by cocycles modulo boundaries are inputs.
The annihilator is the actual orbit-list cardinality; it is not assumed.

The following does not construct EG, prove an actual group resolution
computes group cohomology, or prove the topological assembly theorem.
-/
namespace HomogeneousAnnihilation
open SylowAlignment
open CocycleTransfer

universe u v w q z b xx pp cc qq

/-- Integer multiplication as a linear map; commutativity of the integer
scalar action follows from its multiplication law. -/
def scalarMap {A : Type u} (M : ZModule A) (k : Int) : ZLinearMap M M where
  toFun := M.smul k
  mapZero := M.smulZero k
  mapAdd := M.smulAdd k
  mapSmul := by
    intro m a
    rw [← M.mulSmul,← M.mulSmul,Int.mul_comm]

theorem sumOverScalar {A : Type u} {I : Type v} (M : ZModule A)
    (xs : List I) (f : I → A) (k : Int) :
    M.smul k (sumOver M xs f)=sumOver M xs (fun i=>M.smul k (f i)) :=
  mapSumOver (scalarMap M k) xs f

/-- Alternating delete-one homogeneous coboundary, defined on actual
lists. On x::xs its first term deletes x, and the remaining terms are
the negative of the differential with x retained in the prefix. -/
def delta {X : Type u} {A : Type v} (M : ZModule A) :
    (List X → A) → List X → A
  | _, [] => M.zero
  | f, x::xs => M.add (f xs) (M.smul (-1) (delta M (fun ys=>f (x::ys)) xs))

/-- Coboundary commutes with every integer-linear coefficient map. -/
theorem deltaMapValue {X : Type u} {A : Type v} {B : Type w}
    {M : ZModule A} {N : ZModule B} (g : ZLinearMap M N)
    (f : List X → A) (xs : List X) :
    delta N (fun ys=>g.toFun (f ys)) xs=g.toFun (delta M f xs) := by
  induction xs generalizing f with
  | nil => exact g.mapZero.symm
  | cons x xs ih =>
    simp only [delta]
    rw [g.mapAdd,g.mapSmul,ih]

/-- Coboundary commutes with applying the same map to each list entry. -/
theorem deltaMapInput {X : Type u} {Y : Type v} {A : Type w}
    (M : ZModule A) (g : X → Y) (f : List Y → A) (xs : List X) :
    delta M (fun ys=>f (ys.map g)) xs=delta M f (xs.map g) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,delta]
    exact congrArg (fun z=>M.add (f (xs.map g)) (M.smul (-1) z)) (ih (fun ys=>f (g x::ys)))

/-- In a fixed degree the differential uses only values on one-shorter
lists, so no assertion about cochains outside their degree is needed. -/
theorem deltaCongrLength {X : Type u} {A : Type v} (M : ZModule A)
    (f g : List X → A) (xs : List X)
    (h : ∀ ys, ys.length+1=xs.length → f ys=g ys) :
    delta M f xs=delta M g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    have hhead := h xs (by simp)
    have htail := ih (fun ys=>f (x::ys)) (fun ys=>g (x::ys)) (by
      intro ys hy
      apply h
      simp only [List.length_cons]
      omega)
    simp only [delta]
    rw [hhead,htail]

/-- Distribute the actual recursive differential over a finite sum of
cochains, including coefficients and multiplicities of the list. -/
theorem deltaSum {X : Type u} {A : Type v} {I : Type w} (M : ZModule A)
    (ts : List I) (f : I → List X → A) (xs : List X) :
    delta M (fun ys=>sumOver M ts (fun t=>f t ys)) xs=
      sumOver M ts (fun t=>delta M (f t) xs) := by
  induction xs generalizing f with
  | nil =>
    change M.zero=sumOver M ts (fun _=>M.zero)
    exact (sumOverZero M ts _ (fun _ _=>rfl)).symm
  | cons x xs ih =>
    change M.add (sumOver M ts (fun t=>f t xs))
      (M.smul (-1) (delta M (fun ys=>sumOver M ts (fun t=>f t (x::ys))) xs))=
      sumOver M ts (fun t=>M.add (f t xs) (M.smul (-1) (delta M (fun ys=>f t (x::ys)) xs)))
    rw [ih (fun t ys=>f t (x::ys)),sumOverScalar,sumOverAdd]

/-- Equivariance required only on homogeneous lists of the given length. -/
def EquivariantAt {P : Type u} {X : Type v} {A : Type w}
    {M : ZModule A} (move : P → X → X) (act : P → ZLinearMap M M)
    (len : Nat) (f : List X → A) : Prop :=
  ∀ p xs, xs.length=len → (act p).toFun (f xs)=f (xs.map (move p))

theorem deltaEquivariant {P : Type u} {X : Type v} {A : Type w}
    {M : ZModule A} (move : P → X → X) (act : P → ZLinearMap M M)
    (len : Nat) (f : List X → A) (hf : EquivariantAt move act len f) :
    EquivariantAt move act (len+1) (delta M f) := by
  intro p xs hxs
  rw [← deltaMapValue (act p) f xs]
  have he := deltaCongrLength M (fun ys=>(act p).toFun (f ys))
    (fun ys=>f (ys.map (move p))) xs (by
      intro ys hy
      apply hf p ys
      omega)
  exact he.trans (deltaMapInput M (move p) f xs)

/-- Sum of evaluations with an additional first entry drawn from the
finite P-invariant orbit list. This lowers the homogeneous degree. -/
def H {X : Type u} {A : Type v} (M : ZModule A)
    (orbit : List X) (f : List X → A) (xs : List X) : A :=
  sumOver M orbit (fun t=>f (t::xs))

def orbitIndex {X : Type u} (orbit : List X) : Int :=
  intSum orbit (fun _=>1)

theorem orbitIndexLength {X : Type u} (orbit : List X) :
    orbitIndex orbit=Int.ofNat orbit.length := by
  unfold orbitIndex
  induction orbit with
  | nil => rfl
  | cons i rest ih =>
    change 1+intSum rest (fun _=>1)=Int.ofNat (rest.length+1)
    rw [ih]
    change 1+(rest.length : Int)=((rest.length+1 : Nat) : Int)
    rw [Int.natCast_add]
    omega

theorem HEquivariant {P : Type u} {X : Type v} {A : Type w}
    {M : ZModule A} (move : P → X → X) (act : P → ZLinearMap M M)
    (orbit : List X) (perm : ∀ p, (orbit.map (move p)).Perm orbit)
    (len : Nat) (f : List X → A) (hf : EquivariantAt move act (len+1) f) :
    EquivariantAt move act len (H M orbit f) := by
  intro p xs hxs
  unfold H
  rw [mapSumOver]
  have he : (fun t=>(act p).toFun (f (t::xs)))=
      (fun t=>f (move p t::xs.map (move p))) := by
    funext t
    exact hf p (t::xs) (by simp [hxs])
  rw [he,← sumOverMap M orbit (move p) (fun t=>f (t::xs.map (move p)))]
  exact sumOverPerm M (perm p) (fun t=>f (t::xs.map (move p)))

/-- If f is closed in positive homogeneous degree m, the coboundary
of Hf is the actual orbit sum of copies of f. For each summand,
closedness on t::xs implies delta(f(t::_))(xs)=f(xs). -/
theorem deltaH {X : Type u} {A : Type v} (M : ZModule A)
    (orbit : List X) (m : Nat) (f : List X → A)
    (closed : ∀ xs, xs.length=m+2 → delta M f xs=M.zero)
    (xs : List X) (hxs : xs.length=m+1) :
    delta M (H M orbit f) xs=M.smul (orbitIndex orbit) (f xs) := by
  unfold H orbitIndex
  rw [deltaSum M orbit (fun t ys=>f (t::ys)) xs]
  have he : (fun t=>delta M (fun ys=>f (t::ys)) xs)=(fun _=>f xs) := by
    funext t
    have hz := closed (t::xs) (by simp [hxs])
    change M.add (f xs) (M.smul (-1) (delta M (fun ys=>f (t::ys)) xs))=M.zero at hz
    exact (eqOfAddNegZero M _ _ hz).symm
  rw [he,sumOverConst]

/-- The degree is positive, so the contracted cochain has the genuine
degree m-1 and equivariance on its m homogeneous entries. -/
theorem contractingPrimitive {P : Type u} {X : Type v} {A : Type w}
    {M : ZModule A} (move : P → X → X) (act : P → ZLinearMap M M)
    (orbit : List X) (perm : ∀ p, (orbit.map (move p)).Perm orbit)
    (m : Nat) (hm : 1≤m) (f : List X → A)
    (hf : EquivariantAt move act (m+1) f)
    (closed : ∀ xs, xs.length=m+2 → delta M f xs=M.zero) :
    EquivariantAt move act ((m-1)+1) (H M orbit f) ∧
      (∀ xs, xs.length=m+1 → delta M (H M orbit f) xs=
        M.smul (orbitIndex orbit) (f xs)) := by
  have he : m-1+1=m := by omega
  rw [he]
  exact ⟨HEquivariant move act orbit perm m f hf,deltaH M orbit m f closed⟩

/-- A homogeneous cocycle is an actual function with equivariance and
closedness at precisely its declared degree. -/
def IsCocycle {P : Type u} {X : Type v} {A : Type w}
    {M : ZModule A} (move : P → X → X) (act : P → ZLinearMap M M)
    (m : Nat) (f : List X → A) : Prop :=
  EquivariantAt move act (m+1) f ∧
    (∀ xs, xs.length=m+2 → delta M f xs=M.zero)

def Cocycle {P : Type u} {X : Type v} {A : Type w}
    {M : ZModule A} (move : P → X → X) (act : P → ZLinearMap M M)
    (m : Nat) : Type (max v w) :=
  {f : List X → A // IsCocycle move act m f}

/-- Integer scaling really sends a presented cocycle to a cocycle. -/
def scaleCocycle {P : Type u} {X : Type v} {A : Type w}
    {M : ZModule A} (move : P → X → X) (act : P → ZLinearMap M M)
    (m : Nat) (k : Int) (f : Cocycle move act m) : Cocycle move act m :=
  ⟨fun xs=>M.smul k (f.val xs),by
    constructor
    · intro p xs hxs
      rw [(act p).mapSmul,f.property.1 p xs hxs]
    · intro xs hxs
      have he := deltaMapValue (scalarMap M k) f.val xs
      change delta M (fun ys=>M.smul k (f.val ys)) xs=M.smul k (delta M f.val xs) at he
      rw [he,f.property.2 xs hxs,M.smulZero]⟩

/-- Additive presentation of one positive-degree local class group
by actual homogeneous cocycles. The projection respects scaling and
kills a presented cocycle when it is a coboundary of an equivariant
primitive in the preceding degree. No annihilator order is assumed. -/
structure HomogeneousPresentation {L : Type v} (Local : ZModule L) where
  X : Type xx
  P : Type pp
  A : Type cc
  coefficients : ZModule A
  move : P → X → X
  act : P → ZLinearMap coefficients coefficients
  orbit : List X
  orbitPerm : ∀ p, (orbit.map (move p)).Perm orbit
  degree : Nat
  positive : 1≤degree
  project : Cocycle move act degree → L
  surj : ∀ a, ∃ f, project f=a
  projectScale : ∀ k f, project (scaleCocycle move act degree k f)=
    Local.smul k (project f)
  projectBoundary : ∀ h : List X → A, EquivariantAt move act ((degree-1)+1) h →
    ∀ f : Cocycle move act degree,
      (∀ xs, xs.length=degree+1 → f.val xs=delta coefficients h xs) →
      project f=Local.zero

def HomogeneousPresentation.index {L : Type v} {Local : ZModule L}
    (D : HomogeneousPresentation.{v,xx,pp,cc} Local) : Int :=
  orbitIndex D.orbit

/-- Every positive-degree class in this homogeneous presentation is
annihilated by the actual orbit index. Choose a cocycle representing
the class and use its explicit preceding-degree primitive. -/
theorem homogeneousAnnihilates {L : Type v} {Local : ZModule L}
    (D : HomogeneousPresentation.{v,xx,pp,cc} Local) (a : L) :
    Local.smul D.index a=Local.zero := by
  obtain ⟨f,hf⟩ := D.surj a
  have hp := contractingPrimitive D.move D.act D.orbit D.orbitPerm D.degree
    D.positive f.val f.property.1 f.property.2
  let g := scaleCocycle D.move D.act D.degree D.index f
  have hz : D.project g=Local.zero := by
    apply D.projectBoundary (H D.coefficients D.orbit f.val) hp.1 g
    intro xs hxs
    exact (hp.2 xs hxs).symm
  have he := D.projectScale D.index f
  change D.project g=Local.smul D.index (D.project f) at he
  rw [hf, hz] at he
  exact he.symm

theorem homogeneousAnnihilatorCardinality {L : Type v} {Local : ZModule L}
    (D : HomogeneousPresentation.{v,xx,pp,cc} Local) (a : L) :
    Local.smul (Int.ofNat D.orbit.length) a=Local.zero := by
  rw [← orbitIndexLength]
  exact homogeneousAnnihilates D a

/-- Input for the original average construction, without the killed
field. The exponent e is specified externally by the actual orbit
cardinality certificate. -/
structure AverageInput {L : Type v} (Local : ZModule L) (e : Int) where
  Q : Type q
  finite : TranslatingList Q
  action : Action finite Local
  J : L → Prop
  jZero : J Local.zero
  jAdd : ∀ a b, J a → J b → J (Local.add a b)
  jSmul : ∀ k a, J a → J (Local.smul k a)
  a : L
  difference : Q → L
  deltaIn : ∀ g, J (difference g)
  cosetLaw : ∀ g, (action.act g).toFun a=Local.add a (difference g)
  inverse : Int
  correction : Int
  inverseLaw : inverse*finite.index=1+correction*e

/-- Supply the old record with a previously derived annihilation
theorem, rather than requiring that input to contain it. -/
def AverageInput.build {L : Type v} {Local : ZModule L} {e : Int}
    (D : AverageInput.{v,q} Local e) (hk : Local.smul e D.a=Local.zero) :
    AverageData.{v,q} Local where
  Q := D.Q
  elements := D.finite.elements
  act := D.action.act
  translate := D.finite.translate
  perm := D.finite.perm
  actionLaw := D.action.actionLaw
  J := D.J
  jZero := D.jZero
  jAdd := D.jAdd
  jSmul := D.jSmul
  a := D.a
  delta := D.difference
  deltaIn := D.deltaIn
  cosetLaw := D.cosetLaw
  exponent := e
  inverse := D.inverse
  correction := D.correction
  killed := hk
  inverseLaw := D.inverseLaw

/-- The old invariant representative can now be formed using the
explicit homogeneous primitive for the distinguished local class. -/
def homogeneousAverageData {L : Type v} {Local : ZModule L}
    (H : HomogeneousPresentation.{v,xx,pp,cc} Local)
    (V : AverageInput.{v,q} Local H.index) : AverageData.{v,q} Local :=
  V.build (homogeneousAnnihilates H V.a)

/-- Simultaneous primary alignment with both kinds of transfer identities
and the positive-degree annihilator derived from presentations. The
averaging input contains no killed-field assumption. Remaining modular
inverse, Bezout and action-matching hypotheses are explicit. -/
theorem alignHomogeneous {A : Type u} {I : Type w}
    {B : I → Type v}
    (M : ZModule A) (L : (i : I) → ZModule (B i))
    (D : (i : I) → Presentation.{u,v,q,z,b} M (L i))
    (H : (i : I) → HomogeneousPresentation.{v,xx,pp,cc} (L i))
    (V : (i : I) → AverageInput.{v,qq} (L i) (H i).index)
    (xs : List I) (hn : xs.Nodup) (hall : ∀ i, i∈xs)
    (inv correction : I → Int)
    (hinv : ∀ i, inv i*(D i).finite.index=1+correction i*(H i).index)
    (hfixBridge : ∀ i (a : B i), (∀ g : (V i).Q, ((V i).action.act g).toFun a=a) →
      ∀ g : (D i).Q, ((D i).lAct.act g).toFun a=a)
    (hcoprime : ∀ i j, i≠j → ∃ b b' : Int,
      b*(H i).index+b'*(H j).index=1) :
    ∃ globalClass : A, ∀ i,
      (∀ g : (V i).Q, ((V i).action.act g).toFun ((D i).res.toFun globalClass)=
        (D i).res.toFun globalClass) ∧
      (∃ j, (V i).J j ∧ (D i).res.toFun globalClass=(L i).add (V i).a j) := by
  let Avg : (i : I) → AverageData.{v,qq} (L i) :=
    fun i => homogeneousAverageData (H i) (V i)
  -- Instantiate the original alignment theorem directly so the
  -- translating lists of the transfer and averaging presentations
  -- may have different universe levels.
  exact simultaneousPrimeAlignment M L Avg xs hn hall
    (fun i => (D i).res) (fun i => (D i).cor)
    (fun i => (D i).finite.index) inv correction
    (fun i a => homogeneousAnnihilates (H i) a) hinv
    (fun i a h => resCorFixed (D i) a (hfixBridge i a h)) hcoprime

#print axioms HomogeneousAnnihilation.scalarMap
#print axioms HomogeneousAnnihilation.sumOverScalar
#print axioms HomogeneousAnnihilation.deltaMapValue
#print axioms HomogeneousAnnihilation.deltaMapInput
#print axioms HomogeneousAnnihilation.deltaCongrLength
#print axioms HomogeneousAnnihilation.deltaSum
#print axioms HomogeneousAnnihilation.deltaEquivariant
#print axioms HomogeneousAnnihilation.orbitIndexLength
#print axioms HomogeneousAnnihilation.HEquivariant
#print axioms HomogeneousAnnihilation.deltaH
#print axioms HomogeneousAnnihilation.contractingPrimitive
#print axioms HomogeneousAnnihilation.scaleCocycle
#print axioms HomogeneousAnnihilation.homogeneousAnnihilates
#print axioms HomogeneousAnnihilation.homogeneousAnnihilatorCardinality
#print axioms HomogeneousAnnihilation.AverageInput.build
#print axioms HomogeneousAnnihilation.homogeneousAverageData
#print axioms HomogeneousAnnihilation.alignHomogeneous

end HomogeneousAnnihilation

/-!
# The actual homogeneous equivariant cocycle quotient

Class addition and integer scaling are built on the quotient of the
cocycle subtype by equivariant coboundaries at the declared degree.
Values of representatives on lists of other lengths are immaterial.
The degree is positive when invoking the preceding-degree presentation.

This constructs the homogeneous quotient itself, not an identification
with the cohomology of any particular group resolution or space.
-/
namespace HomogeneousClasses
open SylowAlignment
open CocycleTransfer
open HomogeneousAnnihilation

universe u v w

/-- Coboundary of the zero cochain. -/
theorem deltaZero {X : Type u} {A : Type v} (M : ZModule A) (xs : List X) :
    delta M (fun _=>M.zero) xs=M.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change M.add M.zero (M.smul (-1) (delta M (fun _=>M.zero) xs))=M.zero
    rw [ih,M.smulZero,M.zeroAdd]

/-- Pointwise addition commutes with the actual recursive differential. -/
theorem deltaAdd {X : Type u} {A : Type v} (M : ZModule A)
    (f g : List X → A) (xs : List X) :
    delta M (fun ys=>M.add (f ys) (g ys)) xs=
      M.add (delta M f xs) (delta M g xs) := by
  induction xs generalizing f g with
  | nil =>
    exact (M.zeroAdd M.zero).symm
  | cons x xs ih =>
    simp only [delta]
    rw [ih (fun ys=>f (x::ys)) (fun ys=>g (x::ys)),M.smulAdd,addReorder]

/-- Integer scaling commutes with differential. -/
theorem deltaScalar {X : Type u} {A : Type v} (M : ZModule A) (k : Int)
    (f : List X → A) (xs : List X) :
    delta M (fun ys=>M.smul k (f ys)) xs=M.smul k (delta M f xs) :=
  deltaMapValue (scalarMap M k) f xs

/-- Differential squared is zero on all lists. The recursion retains
the first entry in the tail differential, so the two leading terms
cancel exactly, and induction kills the remaining double differential. -/
theorem deltaSquared {X : Type u} {A : Type v} (M : ZModule A)
    (f : List X → A) (xs : List X) :
    delta M (delta M f) xs=M.zero := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    change M.add (delta M f xs)
      (M.smul (-1) (delta M (fun ys=>M.add (f ys)
        (M.smul (-1) (delta M (fun zs=>f (x::zs)) ys))) xs))=M.zero
    rw [deltaAdd,deltaScalar,ih (fun zs=>f (x::zs)),M.smulZero,addZero,addNeg]

variable {P : Type u} {X : Type v} {A : Type w} {M : ZModule A}
variable (move : P → X → X) (act : P → ZLinearMap M M)

theorem equivZero (len : Nat) :
    EquivariantAt move act len (fun _=>M.zero) :=
  fun p _ _ => (act p).mapZero

theorem equivAdd (len : Nat) (f g : List X → A)
    (hf : EquivariantAt move act len f) (hg : EquivariantAt move act len g) :
    EquivariantAt move act len (fun xs=>M.add (f xs) (g xs)) := by
  intro p xs hxs
  rw [(act p).mapAdd,hf p xs hxs,hg p xs hxs]

theorem equivScalar (len : Nat) (k : Int) (f : List X → A)
    (hf : EquivariantAt move act len f) :
    EquivariantAt move act len (fun xs=>M.smul k (f xs)) := by
  intro p xs hxs
  rw [(act p).mapSmul,hf p xs hxs]

variable (m : Nat)

/-- The zero cocycle, and pointwise addition of two actual cocycles. -/
def zeroCocycle : Cocycle move act m :=
  ⟨fun _=>M.zero,⟨equivZero move act (m+1),fun xs _=>deltaZero M xs⟩⟩

def addCocycle (f g : Cocycle move act m) : Cocycle move act m :=
  ⟨fun xs=>M.add (f.val xs) (g.val xs),by
    constructor
    · exact equivAdd move act (m+1) f.val g.val f.property.1 g.property.1
    · intro xs hxs
      rw [deltaAdd,f.property.2 xs hxs,g.property.2 xs hxs,M.zeroAdd]⟩

/-- A boundary from an actual equivariant cochain is indeed a cocycle:
the differential is equivariant and its square is zero. -/
def boundaryCocycle (h : List X → A) (hh : EquivariantAt move act m h) :
    Cocycle move act m :=
  ⟨delta M h,⟨deltaEquivariant move act m h hh,fun xs _=>deltaSquared M h xs⟩⟩

/-- Actual cocycles form a Z-module on their full representative
functions. The quotient below imposes only the declared-degree equality. -/
def cocycleModule : ZModule (Cocycle move act m) where
  zero := zeroCocycle move act m
  add := addCocycle move act m
  smul := scaleCocycle move act m
  addAssoc := fun f g h => Subtype.ext (funext (fun xs=>M.addAssoc (f.val xs) (g.val xs) (h.val xs)))
  addComm := fun f g => Subtype.ext (funext (fun xs=>M.addComm (f.val xs) (g.val xs)))
  zeroAdd := fun f => Subtype.ext (funext (fun xs=>M.zeroAdd (f.val xs)))
  addSmul := fun k l f => Subtype.ext (funext (fun xs=>M.addSmul k l (f.val xs)))
  mulSmul := fun k l f => Subtype.ext (funext (fun xs=>M.mulSmul k l (f.val xs)))
  smulAdd := fun k f g => Subtype.ext (funext (fun xs=>M.smulAdd k (f.val xs) (g.val xs)))
  smulZero := fun k => Subtype.ext (funext (fun _=>M.smulZero k))
  zeroSmul := fun f => Subtype.ext (funext (fun xs=>M.zeroSmul (f.val xs)))
  oneSmul := fun f => Subtype.ext (funext (fun xs=>M.oneSmul (f.val xs)))

/-- Two cocycles are equivalent precisely when the difference on
lists of length m+1 is a coboundary of a cochain equivariant at m.
The representatives need not agree on other list lengths. -/
def Rel (f g : Cocycle move act m) : Prop :=
  ∃ h : List X → A, EquivariantAt move act m h ∧
    ∀ xs, xs.length=m+1 → f.val xs=M.add (g.val xs) (delta M h xs)

theorem relRefl (f : Cocycle move act m) : Rel move act m f f := by
  refine ⟨fun _=>M.zero,equivZero move act m,?_⟩
  intro xs _
  rw [deltaZero,addZero]

theorem relSymm {f g : Cocycle move act m}
    (hfg : Rel move act m f g) : Rel move act m g f := by
  obtain ⟨h,hh,he⟩ := hfg
  refine ⟨fun xs=>M.smul (-1) (h xs),equivScalar move act m (-1) h hh,?_⟩
  intro xs hxs
  rw [deltaScalar,he xs hxs,M.addAssoc,addNeg,addZero]

theorem relTrans {f g k : Cocycle move act m}
    (hfg : Rel move act m f g) (hgk : Rel move act m g k) :
    Rel move act m f k := by
  obtain ⟨h,hh,he⟩ := hfg
  obtain ⟨t,ht,te⟩ := hgk
  refine ⟨fun xs=>M.add (t xs) (h xs),equivAdd move act m t h ht hh,?_⟩
  intro xs hxs
  rw [he xs hxs,te xs hxs,deltaAdd,M.addAssoc]

/-- A relation of equal values in the declared degree is witnessed
by the zero primitive, without assuming equality of full functions. -/
theorem relEqAt {f g : Cocycle move act m}
    (he : ∀ xs, xs.length=m+1 → f.val xs=g.val xs) :
    Rel move act m f g := by
  refine ⟨fun _=>M.zero,equivZero move act m,?_⟩
  intro xs hxs
  rw [deltaZero,addZero,he xs hxs]

theorem relAdd {f f' g g' : Cocycle move act m}
    (hf : Rel move act m f f') (hg : Rel move act m g g') :
    Rel move act m (addCocycle move act m f g) (addCocycle move act m f' g') := by
  obtain ⟨h,hh,he⟩ := hf
  obtain ⟨t,ht,te⟩ := hg
  refine ⟨fun xs=>M.add (h xs) (t xs),equivAdd move act m h t hh ht,?_⟩
  intro xs hxs
  change M.add (f.val xs) (g.val xs)=
    M.add (M.add (f'.val xs) (g'.val xs)) (delta M (fun ys=>M.add (h ys) (t ys)) xs)
  rw [he xs hxs,te xs hxs,deltaAdd,addReorder]

theorem relScale (k : Int) {f g : Cocycle move act m}
    (hf : Rel move act m f g) :
    Rel move act m (scaleCocycle move act m k f) (scaleCocycle move act m k g) := by
  obtain ⟨h,hh,he⟩ := hf
  refine ⟨fun xs=>M.smul k (h xs),equivScalar move act m k h hh,?_⟩
  intro xs hxs
  change M.smul k (f.val xs)=
    M.add (M.smul k (g.val xs)) (delta M (fun ys=>M.smul k (h ys)) xs)
  rw [he xs hxs,deltaScalar,M.smulAdd]

/-- The declared coboundary relation is a proved equivalence relation. -/
def classSetoid : Setoid (Cocycle move act m) where
  r := Rel move act m
  iseqv := ⟨relRefl move act m,relSymm move act m,relTrans move act m⟩

def Cohomology : Type (max v w) := Quotient (classSetoid move act m)

/-- The actual quotient projection. -/
def classOf (f : Cocycle move act m) : Cohomology move act m :=
  Quotient.mk (classSetoid move act m) f

def zeroClass : Cohomology move act m :=
  classOf move act m (zeroCocycle move act m)

theorem classEqAt {f g : Cocycle move act m}
    (he : ∀ xs, xs.length=m+1 → f.val xs=g.val xs) :
    classOf move act m f=classOf move act m g :=
  Quotient.sound (relEqAt move act m he)

def addClass (x y : Cohomology move act m) : Cohomology move act m :=
  Quotient.liftOn₂ x y
    (fun f g=>classOf move act m (addCocycle move act m f g))
    (fun _ _ _ _ hf hg=>Quotient.sound (relAdd move act m hf hg))

def scaleClass (k : Int) (x : Cohomology move act m) : Cohomology move act m :=
  Quotient.liftOn x
    (fun f=>classOf move act m (scaleCocycle move act m k f))
    (fun _ _ h=>Quotient.sound (relScale move act m k h))

/-- All quotient module laws descend from actual pointwise cocycle
operations, by quotient induction on the representatives. -/
def cohomologyModule : ZModule (Cohomology move act m) where
  zero := zeroClass move act m
  add := addClass move act m
  smul := scaleClass move act m
  addAssoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro f g h
    apply classEqAt move act m
    intro xs _
    exact M.addAssoc (f.val xs) (g.val xs) (h.val xs)
  addComm := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro f g
    apply classEqAt move act m
    intro xs _
    exact M.addComm (f.val xs) (g.val xs)
  zeroAdd := by
    intro x
    refine Quotient.inductionOn x ?_
    intro f
    apply classEqAt move act m
    intro xs _
    exact M.zeroAdd (f.val xs)
  addSmul := by
    intro k l x
    refine Quotient.inductionOn x ?_
    intro f
    apply classEqAt move act m
    intro xs _
    exact M.addSmul k l (f.val xs)
  mulSmul := by
    intro k l x
    refine Quotient.inductionOn x ?_
    intro f
    apply classEqAt move act m
    intro xs _
    exact M.mulSmul k l (f.val xs)
  smulAdd := by
    intro k x y
    refine Quotient.inductionOn₂ x y ?_
    intro f g
    apply classEqAt move act m
    intro xs _
    exact M.smulAdd k (f.val xs) (g.val xs)
  smulZero := by
    intro k
    apply classEqAt move act m
    intro xs _
    exact M.smulZero k
  zeroSmul := by
    intro x
    refine Quotient.inductionOn x ?_
    intro f
    apply classEqAt move act m
    intro xs _
    exact M.zeroSmul (f.val xs)
  oneSmul := by
    intro x
    refine Quotient.inductionOn x ?_
    intro f
    apply classEqAt move act m
    intro xs _
    exact M.oneSmul (f.val xs)

/-- The class projection is a genuine integer-linear quotient map. -/
def projection : ZLinearMap (cocycleModule move act m) (cohomologyModule move act m) where
  toFun := classOf move act m
  mapZero := rfl
  mapAdd := fun _ _=>rfl
  mapSmul := fun _ _=>rfl

theorem projectionSurj (a : Cohomology move act m) :
    ∃ f, (projection move act m).toFun f=a :=
  Quotient.exists_rep a

/-- The kernel is exactly the equivariant coboundary relation in
the declared degree. This is stronger than the C309 boundary law. -/
theorem classZeroIff (f : Cocycle move act m) :
    classOf move act m f=zeroClass move act m ↔
      ∃ h : List X → A, EquivariantAt move act m h ∧
        ∀ xs, xs.length=m+1 → f.val xs=delta M h xs := by
  constructor
  · intro h
    have he : Rel move act m f (zeroCocycle move act m) :=
      Quotient.exact h
    obtain ⟨g,hg,ge⟩ := he
    refine ⟨g,hg,?_⟩
    intro xs hxs
    have hh := ge xs hxs
    change f.val xs=M.add M.zero (delta M g xs) at hh
    rwa [M.zeroAdd] at hh
  · rintro ⟨h,hh,he⟩
    apply Quotient.sound
    refine ⟨h,hh,?_⟩
    intro xs hxs
    change f.val xs=M.add M.zero (delta M h xs)
    rw [M.zeroAdd,he xs hxs]

theorem boundaryZero (h : List X → A) (hh : EquivariantAt move act m h) :
    classOf move act m (boundaryCocycle move act m h hh)=zeroClass move act m :=
  (classZeroIff move act m _).mpr ⟨h,hh,fun _ _=>rfl⟩

/-- Instantiate the former abstract class presentation using the
actual quotient map. This requires only positive degree and the
orbit-permutation certificate for the annihilator argument. -/
def actualPresentation (hm : 1≤m) (orbit : List X)
    (perm : ∀ p, (orbit.map (move p)).Perm orbit) :
    HomogeneousPresentation (cohomologyModule move act m) where
  X := X
  P := P
  A := A
  coefficients := M
  move := move
  act := act
  orbit := orbit
  orbitPerm := perm
  degree := m
  positive := hm
  project := classOf move act m
  surj := projectionSurj move act m
  projectScale := fun _ _=>rfl
  projectBoundary := by
    intro h hh f he
    apply (classZeroIff move act m f).mpr
    have hlen : m-1+1=m := by omega
    rw [hlen] at hh
    exact ⟨h,hh,he⟩

/-- The actual quotient has the desired annihilator, with no abstract
projection, surjectivity, scaling, or boundary law left to assume. -/
theorem quotientKilled (hm : 1≤m) (orbit : List X)
    (perm : ∀ p, (orbit.map (move p)).Perm orbit)
    (a : Cohomology move act m) :
    (cohomologyModule move act m).smul (Int.ofNat orbit.length) a=
      (cohomologyModule move act m).zero :=
  homogeneousAnnihilatorCardinality (actualPresentation move act m hm orbit perm) a

#print axioms HomogeneousClasses.deltaZero
#print axioms HomogeneousClasses.deltaAdd
#print axioms HomogeneousClasses.deltaScalar
#print axioms HomogeneousClasses.deltaSquared
#print axioms HomogeneousClasses.equivZero
#print axioms HomogeneousClasses.equivAdd
#print axioms HomogeneousClasses.equivScalar
#print axioms HomogeneousClasses.boundaryCocycle
#print axioms HomogeneousClasses.cocycleModule
#print axioms HomogeneousClasses.relRefl
#print axioms HomogeneousClasses.relSymm
#print axioms HomogeneousClasses.relTrans
#print axioms HomogeneousClasses.relEqAt
#print axioms HomogeneousClasses.relAdd
#print axioms HomogeneousClasses.relScale
#print axioms HomogeneousClasses.classSetoid
#print axioms HomogeneousClasses.classEqAt
#print axioms HomogeneousClasses.addClass
#print axioms HomogeneousClasses.scaleClass
#print axioms HomogeneousClasses.cohomologyModule
#print axioms HomogeneousClasses.projection
#print axioms HomogeneousClasses.projectionSurj
#print axioms HomogeneousClasses.classZeroIff
#print axioms HomogeneousClasses.boundaryZero
#print axioms HomogeneousClasses.actualPresentation
#print axioms HomogeneousClasses.quotientKilled

end HomogeneousClasses

/-!
# Restriction and transfer on the actual homogeneous quotients

Two commuting families of actions act on a common vertex set and
integer module. The second family has a finite translating list,
explicit composition and inverse laws. Restriction forgets its
equivariance; transfer is the actual sum of translates. All maps
below descend through the degree-specific coboundary relation
constructed above, without an abstract class-presentation premise.

No identification with an actual group resolution, geometric space,
or relative Postnikov tower is asserted.
-/
namespace OnClasses
open SylowAlignment
open CocycleTransfer
open HomogeneousAnnihilation
open HomogeneousClasses

universe p q x a w

/-- Explicit commuting vertex and coefficient actions, with the finite
second-family multiplication represented by a permuting list. -/
structure Actions (P : Type p) (Q : Type q) (X : Type x)
    {A : Type a} (M : ZModule A) where
  finite : TranslatingList Q
  pMove : P → X → X
  qMove : Q → X → X
  pAct : P → ZLinearMap M M
  qAct : Q → ZLinearMap M M
  inverse : Q → Q
  moveLaw : ∀ g h t, qMove g (qMove h t)=qMove (finite.translate g h) t
  actLaw : ∀ g h v, (qAct g).toFun ((qAct h).toFun v)=
    (qAct (finite.translate g h)).toFun v
  moveInvLeft : ∀ g t, qMove (inverse g) (qMove g t)=t
  moveInvRight : ∀ g t, qMove g (qMove (inverse g) t)=t
  actInvLeft : ∀ g v, (qAct (inverse g)).toFun ((qAct g).toFun v)=v
  actInvRight : ∀ g v, (qAct g).toFun ((qAct (inverse g)).toFun v)=v
  moveCommute : ∀ p g t, pMove p (qMove g t)=qMove g (pMove p t)
  actCommute : ∀ p g v, (pAct p).toFun ((qAct g).toFun v)=
    (qAct g).toFun ((pAct p).toFun v)

variable {P : Type p} {Q : Type q} {X : Type x} {A : Type a}
variable {M : ZModule A} (D : Actions P Q X M)

def back (g : Q) : X → X := D.qMove (D.inverse g)

/-- The inverse composition law is derived from the two-sided inverse
and composition laws, rather than assumed as a translated-cochain law. -/
theorem backComp (g h : Q) (t : X) :
    back D h (back D g t)=back D (D.finite.translate g h) t := by
  have hl : D.qMove (D.finite.translate g h) (back D h (back D g t))=t := by
    rw [← D.moveLaw g h]
    unfold back
    rw [D.moveInvRight,D.moveInvRight]
  have hr : D.qMove (D.finite.translate g h) (back D (D.finite.translate g h) t)=t :=
    D.moveInvRight _ _
  have he := congrArg (back D (D.finite.translate g h)) (hl.trans hr.symm)
  change D.qMove (D.inverse (D.finite.translate g h))
      (D.qMove (D.finite.translate g h) (back D h (back D g t)))=
    D.qMove (D.inverse (D.finite.translate g h))
      (D.qMove (D.finite.translate g h) (back D (D.finite.translate g h) t)) at he
  rw [D.moveInvLeft,D.moveInvLeft] at he
  exact he

theorem mapComp {Y : Type u} {Z : Type v} {W : Type w}
    (xs : List Y) (f : Y → Z) (g : Z → W) (h : Y → W)
    (he : ∀ t, g (f t)=h t) :
    (xs.map f).map g=xs.map h := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons,he,ih]

theorem mapComm {Y : Type u} (xs : List Y) (f g : Y → Y)
    (he : ∀ t, g (f t)=f (g t)) : (xs.map f).map g=(xs.map g).map f := by
  induction xs with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons,he,ih]

theorem mapForwardBack (g : Q) (xs : List X) :
    (xs.map (D.qMove g)).map (back D g)=xs := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons]
    rw [show back D g (D.qMove g t)=t from D.moveInvLeft g t,ih]

theorem mapBackForward (g : Q) (xs : List X) :
    (xs.map (back D g)).map (D.qMove g)=xs := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons]
    rw [show D.qMove g (back D g t)=t from D.moveInvRight g t,ih]

/-- Global equivariance is equivariance for both tagged families. -/
def bothMove : Sum P Q → X → X
  | .inl p => D.pMove p
  | .inr q => D.qMove q

def bothAct : Sum P Q → ZLinearMap M M
  | .inl p => D.pAct p
  | .inr q => D.qAct q

/-- The translate of a cochain uses the inverse vertex action and
the forward coefficient action. -/
def translateFn (g : Q) (f : List X → A) (xs : List X) : A :=
  (D.qAct g).toFun (f (xs.map (back D g)))

theorem translateComp (g h : Q) (f : List X → A) (xs : List X) :
    translateFn D g (translateFn D h f) xs=
      translateFn D (D.finite.translate g h) f xs := by
  unfold translateFn
  rw [D.actLaw]
  rw [mapComp xs (back D g) (back D h) (back D (D.finite.translate g h)) (backComp D g h)]

theorem translateP (g : Q) (len : Nat) (f : List X → A)
    (hf : EquivariantAt D.pMove D.pAct len f) :
    EquivariantAt D.pMove D.pAct len (translateFn D g f) := by
  intro p xs hxs
  unfold translateFn
  rw [D.actCommute,hf p (xs.map (back D g)) (by simpa using hxs)]
  rw [mapComm xs (back D g) (D.pMove p) (D.moveCommute p (D.inverse g))]

theorem translateDelta (g : Q) (f : List X → A) (xs : List X) :
    delta M (translateFn D g f) xs=translateFn D g (delta M f) xs := by
  unfold translateFn
  rw [deltaMapValue,deltaMapInput]

theorem translateZero (g : Q) (xs : List X) :
    translateFn D g (fun _=>M.zero) xs=M.zero :=
  (D.qAct g).mapZero

theorem translateAdd (g : Q) (f h : List X → A) (xs : List X) :
    translateFn D g (fun ys=>M.add (f ys) (h ys)) xs=
      M.add (translateFn D g f xs) (translateFn D g h xs) :=
  (D.qAct g).mapAdd _ _

theorem translateScale (g : Q) (k : Int) (f : List X → A) (xs : List X) :
    translateFn D g (fun ys=>M.smul k (f ys)) xs=
      M.smul k (translateFn D g f xs) :=
  (D.qAct g).mapSmul _ _

/-- The norm is an actual finite sum of translated cochains. -/
def normFn (f : List X → A) (xs : List X) : A :=
  sumOver M D.finite.elements (fun g=>translateFn D g f xs)

theorem normP (len : Nat) (f : List X → A)
    (hf : EquivariantAt D.pMove D.pAct len f) :
    EquivariantAt D.pMove D.pAct len (normFn D f) := by
  intro p xs hxs
  unfold normFn
  rw [mapSumOver]
  apply congrArg (sumOver M D.finite.elements)
  funext g
  exact translateP D g len f hf p xs hxs

/-- Translate of the norm equals the norm by actual permutation of
the translating list. This holds on all lists. -/
theorem normFixed (g : Q) (f : List X → A) (xs : List X) :
    translateFn D g (normFn D f) xs=normFn D f xs := by
  change (D.qAct g).toFun (sumOver M D.finite.elements
    (fun h=>translateFn D h f (xs.map (back D g))))=
    sumOver M D.finite.elements (fun h=>translateFn D h f xs)
  rw [mapSumOver]
  have he : (fun h=>(D.qAct g).toFun (translateFn D h f (xs.map (back D g))))=
      (fun h=>translateFn D (D.finite.translate g h) f xs) := by
    funext h
    exact translateComp D g h f xs
  rw [he,← sumOverMap M D.finite.elements (D.finite.translate g)
    (fun h=>translateFn D h f xs)]
  exact sumOverPerm M (D.finite.perm g) (fun h=>translateFn D h f xs)

/-- The norm is genuinely second-family equivariant, not just fixed
in the local quotient. -/
theorem normQ (f : List X → A) (g : Q) (xs : List X) :
    (D.qAct g).toFun (normFn D f xs)=normFn D f (xs.map (D.qMove g)) := by
  have h := normFixed D g f (xs.map (D.qMove g))
  change (D.qAct g).toFun (normFn D f ((xs.map (D.qMove g)).map (back D g)))=
    normFn D f (xs.map (D.qMove g)) at h
  rw [mapForwardBack] at h
  exact h

theorem normBoth (len : Nat) (f : List X → A)
    (hf : EquivariantAt D.pMove D.pAct len f) :
    EquivariantAt (bothMove D) (bothAct D) len (normFn D f) := by
  intro g xs hxs
  cases g with
  | inl p => exact normP D len f hf p xs hxs
  | inr q => exact normQ D f q xs

theorem normDelta (f : List X → A) (xs : List X) :
    delta M (normFn D f) xs=normFn D (delta M f) xs := by
  unfold normFn
  rw [deltaSum M D.finite.elements (fun g=>translateFn D g f) xs]
  apply congrArg (sumOver M D.finite.elements)
  funext g
  exact translateDelta D g f xs

theorem normZero (xs : List X) :
    normFn D (fun _=>M.zero) xs=M.zero :=
  sumOverZero M D.finite.elements _ (fun g _=>translateZero D g xs)

theorem normAdd (f h : List X → A) (xs : List X) :
    normFn D (fun ys=>M.add (f ys) (h ys)) xs=
      M.add (normFn D f xs) (normFn D h xs) := by
  unfold normFn
  have he : (fun g=>translateFn D g (fun ys=>M.add (f ys) (h ys)) xs)=
      (fun g=>M.add (translateFn D g f xs) (translateFn D g h xs)) := by
    funext g
    exact translateAdd D g f h xs
  rw [he,sumOverAdd]

theorem normScale (k : Int) (f : List X → A) (xs : List X) :
    normFn D (fun ys=>M.smul k (f ys)) xs=M.smul k (normFn D f xs) := by
  unfold normFn
  rw [sumOverScalar]
  apply congrArg (sumOver M D.finite.elements)
  funext g
  exact translateScale D g k f xs

/-- Norm of a global-equivariant cochain equals index times the
cochain in its declared length only; no off-degree identity is used. -/
theorem normOnFixed (len : Nat) (f : List X → A)
    (hf : EquivariantAt (bothMove D) (bothAct D) len f)
    (xs : List X) (hxs : xs.length=len) :
    normFn D f xs=M.smul D.finite.index (f xs) := by
  have he : (fun g=>translateFn D g f xs)=(fun _=>f xs) := by
    funext g
    have h := hf (Sum.inr g) (xs.map (back D g)) (by simpa using hxs)
    change (D.qAct g).toFun (f (xs.map (back D g)))=
      f ((xs.map (back D g)).map (D.qMove g)) at h
    rw [mapBackForward] at h
    exact h
  unfold normFn TranslatingList.index
  rw [he,sumOverConst]

variable (m : Nat)

abbrev LCoc := Cocycle D.pMove D.pAct m
abbrev GCoc := Cocycle (bothMove D) (bothAct D) m
abbrev LClass := Cohomology D.pMove D.pAct m
abbrev GClass := Cohomology (bothMove D) (bothAct D) m

abbrev localModule : ZModule (LClass D m) :=
  cohomologyModule D.pMove D.pAct m
abbrev globalModule : ZModule (GClass D m) :=
  cohomologyModule (bothMove D) (bothAct D) m

/-- Forget the second equivariance, without changing the representative. -/
def resCoc (f : GCoc D m) : LCoc D m :=
  ⟨f.val,⟨fun p xs hxs=>f.property.1 (Sum.inl p) xs hxs,f.property.2⟩⟩

def actCoc (g : Q) (f : LCoc D m) : LCoc D m :=
  ⟨translateFn D g f.val,by
    constructor
    · exact translateP D g (m+1) f.val f.property.1
    · intro xs hxs
      rw [translateDelta]
      change (D.qAct g).toFun (delta M f.val (xs.map (back D g)))=M.zero
      rw [f.property.2 _ (by simpa using hxs),(D.qAct g).mapZero]⟩

def corCoc (f : LCoc D m) : GCoc D m :=
  ⟨normFn D f.val,by
    constructor
    · exact normBoth D (m+1) f.val f.property.1
    · intro xs hxs
      rw [normDelta]
      unfold normFn
      apply sumOverZero
      intro g _
      change (D.qAct g).toFun (delta M f.val (xs.map (back D g)))=M.zero
      rw [f.property.2 _ (by simpa using hxs),(D.qAct g).mapZero]⟩

/-- Restriction respects actual degree-specific coboundary witnesses. -/
theorem resRel {f g : GCoc D m}
    (h : Rel (bothMove D) (bothAct D) m f g) :
    Rel D.pMove D.pAct m (resCoc D m f) (resCoc D m g) := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,fun p xs hxs=>ht (Sum.inl p) xs hxs,he⟩

/-- Translate a chosen primitive to show the translate descends to
the actual local quotient. -/
theorem actRel (q : Q) {f g : LCoc D m}
    (h : Rel D.pMove D.pAct m f g) :
    Rel D.pMove D.pAct m (actCoc D m q f) (actCoc D m q g) := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨translateFn D q t,translateP D q m t ht,?_⟩
  intro xs hxs
  change translateFn D q f.val xs=
    M.add (translateFn D q g.val xs) (delta M (translateFn D q t) xs)
  rw [translateDelta]
  unfold translateFn
  rw [he _ (by simpa using hxs),(D.qAct q).mapAdd]

/-- Trace the actual local primitive to get a global-equivariant
primitive witnessing equality of global quotient classes. -/
theorem corRel {f g : LCoc D m}
    (h : Rel D.pMove D.pAct m f g) :
    Rel (bothMove D) (bothAct D) m (corCoc D m f) (corCoc D m g) := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨normFn D t,normBoth D m t ht,?_⟩
  intro xs hxs
  change normFn D f.val xs=M.add (normFn D g.val xs) (delta M (normFn D t) xs)
  rw [normDelta]
  unfold normFn
  have hh : (fun q=>translateFn D q f.val xs)=
      (fun q=>M.add (translateFn D q g.val xs) (translateFn D q (delta M t) xs)) := by
    funext q
    unfold translateFn
    rw [he _ (by simpa using hxs),(D.qAct q).mapAdd]
  rw [hh,sumOverAdd]

/-- Quotient functions are defined by the actual compatible maps. -/
def resClass (x : GClass D m) : LClass D m :=
  Quotient.liftOn x (fun f=>classOf D.pMove D.pAct m (resCoc D m f))
    (fun _ _ h=>Quotient.sound (resRel D m h))

def actClass (q : Q) (x : LClass D m) : LClass D m :=
  Quotient.liftOn x (fun f=>classOf D.pMove D.pAct m (actCoc D m q f))
    (fun _ _ h=>Quotient.sound (actRel D m q h))

def corClass (x : LClass D m) : GClass D m :=
  Quotient.liftOn x (fun f=>classOf (bothMove D) (bothAct D) m (corCoc D m f))
    (fun _ _ h=>Quotient.sound (corRel D m h))

/-- Actual linear class restriction. Equality of cocycle values in
the declared degree suffices for every quotient law. -/
def res : ZLinearMap (globalModule D m) (localModule D m) where
  toFun := resClass D m
  mapZero := by
    apply classEqAt D.pMove D.pAct m
    intro xs _
    rfl
  mapAdd := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro f g
    apply classEqAt D.pMove D.pAct m
    intro xs _
    rfl
  mapSmul := by
    intro k x
    refine Quotient.inductionOn x ?_
    intro f
    apply classEqAt D.pMove D.pAct m
    intro xs _
    rfl

def qAction (q : Q) : ZLinearMap (localModule D m) (localModule D m) where
  toFun := actClass D m q
  mapZero := by
    apply classEqAt D.pMove D.pAct m
    intro xs _
    exact translateZero D q xs
  mapAdd := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro f g
    apply classEqAt D.pMove D.pAct m
    intro xs _
    exact translateAdd D q f.val g.val xs
  mapSmul := by
    intro k x
    refine Quotient.inductionOn x ?_
    intro f
    apply classEqAt D.pMove D.pAct m
    intro xs _
    exact translateScale D q k f.val xs

/-- Actual linear corestriction on the homogeneous quotients. -/
def cor : ZLinearMap (localModule D m) (globalModule D m) where
  toFun := corClass D m
  mapZero := by
    apply classEqAt (bothMove D) (bothAct D) m
    intro xs _
    exact normZero D xs
  mapAdd := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro f g
    apply classEqAt (bothMove D) (bothAct D) m
    intro xs _
    exact normAdd D f.val g.val xs
  mapSmul := by
    intro k x
    refine Quotient.inductionOn x ?_
    intro f
    apply classEqAt (bothMove D) (bothAct D) m
    intro xs _
    exact normScale D k f.val xs

/-- The induced translating maps on local classes obey composition. -/
theorem qActionComp (q h : Q) (x : LClass D m) :
    (qAction D m q).toFun ((qAction D m h).toFun x)=
      (qAction D m (D.finite.translate q h)).toFun x := by
  refine Quotient.inductionOn x ?_
  intro f
  apply classEqAt D.pMove D.pAct m
  intro xs _
  exact translateComp D q h f.val xs

/-- Evaluation of an actual list sum of local cocycles is the list
sum of their evaluated coefficient vectors. -/
theorem evalSum {I : Type w} (ts : List I) (f : I → LCoc D m) (xs : List X) :
    (sumOver (cocycleModule D.pMove D.pAct m) ts f).val xs=
      sumOver M ts (fun i=>(f i).val xs) := by
  induction ts with
  | nil => rfl
  | cons i rest ih =>
    change M.add ((f i).val xs)
      ((sumOver (cocycleModule D.pMove D.pAct m) rest f).val xs)=
      M.add ((f i).val xs) (sumOver M rest (fun i=>(f i).val xs))
    rw [ih]

/-- First transfer identity on actual classes: restriction of the
actual norm is the sum of the induced translating maps on classes. -/
theorem resCorNorm (x : LClass D m) :
    (res D m).toFun ((cor D m).toFun x)=
      sumOver (localModule D m) D.finite.elements (fun q=>(qAction D m q).toFun x) := by
  refine Quotient.inductionOn x ?_
  intro f
  change classOf D.pMove D.pAct m (resCoc D m (corCoc D m f))=
    sumOver (localModule D m) D.finite.elements
      (fun q=>classOf D.pMove D.pAct m (actCoc D m q f))
  calc
    _ = classOf D.pMove D.pAct m
        (sumOver (cocycleModule D.pMove D.pAct m) D.finite.elements
          (fun q=>actCoc D m q f)) := by
      apply classEqAt D.pMove D.pAct m
      intro xs _
      rw [evalSum D m]
      rfl
    _ = _ := mapSumOver (projection D.pMove D.pAct m) D.finite.elements _

/-- Fixedness required here is fixedness of classes (not cocycle
representatives), since the first identity is an actual class sum. -/
theorem resCorFixed (x : LClass D m)
    (h : ∀ q, (qAction D m q).toFun x=x) :
    (res D m).toFun ((cor D m).toFun x)=(localModule D m).smul D.finite.index x := by
  rw [resCorNorm]
  have he : (fun q=>(qAction D m q).toFun x)=(fun _=>x) := funext h
  rw [he,TranslatingList.index,sumOverConst]

/-- Reverse transfer identity on the actual global quotient. The
global cocycle is fixed under translation only in degree m; this
suffices via classEqAt and avoids any off-degree equality premise. -/
theorem corResIndex (x : GClass D m) :
    (cor D m).toFun ((res D m).toFun x)=(globalModule D m).smul D.finite.index x := by
  refine Quotient.inductionOn x ?_
  intro f
  apply classEqAt (bothMove D) (bothAct D) m
  intro xs hxs
  exact normOnFixed D (m+1) f.val f.property.1 xs hxs

#print axioms OnClasses.backComp
#print axioms OnClasses.mapComp
#print axioms OnClasses.mapComm
#print axioms OnClasses.mapForwardBack
#print axioms OnClasses.mapBackForward
#print axioms OnClasses.translateComp
#print axioms OnClasses.translateP
#print axioms OnClasses.translateDelta
#print axioms OnClasses.translateZero
#print axioms OnClasses.translateAdd
#print axioms OnClasses.translateScale
#print axioms OnClasses.normP
#print axioms OnClasses.normFixed
#print axioms OnClasses.normQ
#print axioms OnClasses.normBoth
#print axioms OnClasses.normDelta
#print axioms OnClasses.normZero
#print axioms OnClasses.normAdd
#print axioms OnClasses.normScale
#print axioms OnClasses.normOnFixed
#print axioms OnClasses.resCoc
#print axioms OnClasses.actCoc
#print axioms OnClasses.corCoc
#print axioms OnClasses.resRel
#print axioms OnClasses.actRel
#print axioms OnClasses.corRel
#print axioms OnClasses.resClass
#print axioms OnClasses.actClass
#print axioms OnClasses.corClass
#print axioms OnClasses.res
#print axioms OnClasses.qAction
#print axioms OnClasses.cor
#print axioms OnClasses.qActionComp
#print axioms OnClasses.evalSum
#print axioms OnClasses.resCorNorm
#print axioms OnClasses.resCorFixed
#print axioms OnClasses.corResIndex

end OnClasses

/-!
# Homogeneous model comparison by the explicit prism

Two equivariant maps of vertex sets induce equal pullbacks in positive
degree on the concrete homogeneous cocycle quotients. The prism is
defined recursively on actual lists and its chain-homotopy formula
is proved without a pre-existing comparison theorem.

This compares homogeneous equivariant quotients on supplied vertex
sets. It does not construct a free resolution of a group or a
topological/Postnikov model.
-/
namespace Prism
open SylowAlignment
open CocycleTransfer
open HomogeneousAnnihilation
open HomogeneousClasses

universe u v w z p

def sub {A : Type u} (M : ZModule A) (a b : A) : A :=
  M.add a (M.smul (-1) b)

theorem negNeg {A : Type u} (M : ZModule A) (a : A) :
    M.smul (-1) (M.smul (-1) a)=a := by
  rw [← M.mulSmul]
  change M.smul 1 a=a
  exact M.oneSmul a

theorem addSub {A : Type u} (M : ZModule A) (a b : A) :
    M.add b (sub M a b)=a := by
  unfold sub
  rw [← M.addAssoc,M.addComm b a,M.addAssoc,addNeg,addZero]

theorem deltaSub {X : Type u} {A : Type v} (M : ZModule A)
    (f g : List X → A) (xs : List X) :
    delta M (fun ys=>sub M (f ys) (g ys)) xs=sub M (delta M f xs) (delta M g xs) := by
  unfold sub
  rw [deltaAdd,deltaScalar]

/-- Insert one transition from F to G with alternating sign. -/
def prism {X : Type u} {Y : Type v} {A : Type w}
    (M : ZModule A) (F G : X → Y) :
    (List Y → A) → List X → A
  | _, [] => M.zero
  | f, t::ts => sub M (f (F t::G t::ts.map G))
      (prism M F G (fun ys=>f (F t::ys)) ts)

theorem prismZero {X : Type u} {Y : Type v} {A : Type w}
    (M : ZModule A) (F G : X → Y) (xs : List X) :
    prism M F G (fun _=>M.zero) xs=M.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sub M M.zero (prism M F G (fun _=>M.zero) xs)=M.zero
    rw [ih]
    unfold sub
    rw [M.smulZero,M.zeroAdd]

theorem prismAdd {X : Type u} {Y : Type v} {A : Type w}
    (M : ZModule A) (F G : X → Y) (f h : List Y → A) (xs : List X) :
    prism M F G (fun ys=>M.add (f ys) (h ys)) xs=
      M.add (prism M F G f xs) (prism M F G h xs) := by
  induction xs generalizing f h with
  | nil => exact (M.zeroAdd M.zero).symm
  | cons x xs ih =>
    simp only [prism,sub]
    rw [ih (fun ys=>f (F x::ys)) (fun ys=>h (F x::ys)),M.smulAdd,addReorder]

theorem prismMapValue {X : Type u} {Y : Type v} {A : Type w} {B : Type z}
    {M : ZModule A} {N : ZModule B} (k : ZLinearMap M N)
    (F G : X → Y) (f : List Y → A) (xs : List X) :
    prism N F G (fun ys=>k.toFun (f ys)) xs=k.toFun (prism M F G f xs) := by
  induction xs generalizing f with
  | nil => exact k.mapZero.symm
  | cons x xs ih =>
    simp only [prism,sub]
    rw [k.mapAdd,k.mapSmul,ih (fun ys=>f (F x::ys))]

theorem prismScalar {X : Type u} {Y : Type v} {A : Type w}
    (M : ZModule A) (F G : X → Y) (k : Int) (f : List Y → A) (xs : List X) :
    prism M F G (fun ys=>M.smul k (f ys)) xs=M.smul k (prism M F G f xs) :=
  prismMapValue (scalarMap M k) F G f xs

theorem prismSub {X : Type u} {Y : Type v} {A : Type w}
    (M : ZModule A) (F G : X → Y) (f h : List Y → A) (xs : List X) :
    prism M F G (fun ys=>sub M (f ys) (h ys)) xs=
      sub M (prism M F G f xs) (prism M F G h xs) := by
  unfold sub
  rw [prismAdd,prismScalar]

/-- A prism evaluation uses only values of the source cochain at
lists one entry longer than the input. -/
theorem prismCongr {X : Type u} {Y : Type v} {A : Type w}
    (M : ZModule A) (F G : X → Y) (f h : List Y → A) (xs : List X)
    (he : ∀ ys, ys.length=xs.length+1 → f ys=h ys) :
    prism M F G f xs=prism M F G h xs := by
  induction xs generalizing f h with
  | nil => rfl
  | cons x xs ih =>
    have hh := he (F x::G x::xs.map G) (by simp)
    have ht := ih (fun ys=>f (F x::ys)) (fun ys=>h (F x::ys)) (by
      intro ys hy
      apply he
      simp only [List.length_cons]
      omega)
    simp only [prism]
    rw [hh,ht]

/-- The one-step cancellation identity underlying the prism formula. -/
theorem cancelStep {A : Type u} (M : ZModule A) (s t c u v b w : A)
    (h : M.add c b=sub M v w) :
    M.add (sub M s (sub M t c)) (sub M (sub M u (sub M v t)) (sub M s b))=
      sub M u w := by
  letI : Std.Associative M.add := ⟨M.addAssoc⟩
  letI : Std.Commutative M.add := ⟨M.addComm⟩
  calc
    _ = M.add (M.add s (M.add (M.smul (-1) t) c))
        (M.add (M.add u (M.add (M.smul (-1) v) t)) (M.add (M.smul (-1) s) b)) := by
      simp only [sub,M.smulAdd,negNeg]
    _ = M.add (M.add s (M.smul (-1) s))
        (M.add (M.add t (M.smul (-1) t))
          (M.add u (M.add (M.smul (-1) v) (M.add c b)))) := by ac_rfl
    _ = M.add u (M.add (M.smul (-1) v) (M.add c b)) := by
      rw [addNeg,addNeg,M.zeroAdd,M.zeroAdd]
    _ = sub M u w := by
      rw [h]
      unfold sub
      rw [← M.addAssoc (M.smul (-1) v) v (M.smul (-1) w),
        M.addComm (M.smul (-1) v) v,addNeg,M.zeroAdd]

/-- Actual prism chain homotopy:
delta(Pr f)+Pr(delta f) = G* f − F* f on every input list. -/
theorem prismIdentity {X : Type u} {Y : Type v} {A : Type w}
    (M : ZModule A) (F G : X → Y) (f : List Y → A) (xs : List X) :
    M.add (delta M (prism M F G f) xs) (prism M F G (delta M f) xs)=
      sub M (f (xs.map G)) (f (xs.map F)) := by
  induction xs generalizing f with
  | nil =>
    change M.add M.zero M.zero=sub M (f []) (f [])
    rw [M.zeroAdd]
    exact (addNeg M (f [])).symm
  | cons x xs ih =>
    change M.add
      (sub M (prism M F G f xs)
        (delta M (fun ys=>sub M (f (F x::G x::ys.map G))
          (prism M F G (fun zs=>f (F x::zs)) ys)) xs))
      (sub M (sub M (f (G x::xs.map G))
        (sub M (f (F x::xs.map G))
          (delta M (fun zs=>f (F x::G x::zs)) (xs.map G))))
        (prism M F G (fun ys=>sub M (f ys) (delta M (fun zs=>f (F x::zs)) ys)) xs))=
      sub M (f (G x::xs.map G)) (f (F x::xs.map F))
    rw [deltaSub,deltaMapInput M G (fun zs=>f (F x::G x::zs)) xs,prismSub]
    exact cancelStep M _ _ _ _ _ _ _ (ih (fun zs=>f (F x::zs)))

/-- Mapping along a commutative square on vertices is compatible
with the explicit prism at the list level. -/
theorem mapSquare {X : Type u} {Y : Type v} {Z : Type w} {W : Type z}
    (xs : List X) (F : X → Y) (G : X → Z) (FY : Y → W) (GZ : Z → W)
    (he : ∀ t, FY (F t)=GZ (G t)) :
    (xs.map F).map FY=(xs.map G).map GZ := by
  induction xs with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons,he,ih]

theorem prismMapInput {X : Type u} {Y : Type v} {A : Type w}
    (M : ZModule A) (F G : X → Y)
    (vx : X → X) (vy : Y → Y)
    (hF : ∀ x, vy (F x)=F (vx x)) (hG : ∀ x, vy (G x)=G (vx x))
    (f : List Y → A) (xs : List X) :
    prism M F G (fun ys=>f (ys.map vy)) xs=
      prism M F G f (xs.map vx) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [prism,List.map_cons,hF,hG]
    rw [mapSquare xs G vx vy G hG]
    exact congrArg (sub M (f (F (vx x)::G (vx x)::(xs.map vx).map G)))
      (ih (fun ys=>f (F (vx x)::ys)))

variable {P : Type p} {X : Type u} {Y : Type v} {A : Type w}
variable {M : ZModule A}
variable (mx : P → X → X) (my : P → Y → Y) (act : P → ZLinearMap M M)

/-- A vertex map is equivariant when it commutes with the given
family of vertex actions. -/
def VertexEquiv (F : X → Y) : Prop :=
  ∀ p x, F (mx p x)=my p (F x)

/-- The prism of a cochain equivariant in length len+1 is equivariant
in length len, not necessarily on any other length. -/
theorem prismEquiv (F G : X → Y)
    (hF : VertexEquiv mx my F) (hG : VertexEquiv mx my G)
    (len : Nat) (f : List Y → A) (hf : EquivariantAt my act (len+1) f) :
    EquivariantAt mx act len (prism M F G f) := by
  intro p xs hxs
  rw [← prismMapValue (act p) F G f xs]
  have he := prismCongr M F G (fun ys=>(act p).toFun (f ys))
    (fun ys=>f (ys.map (my p))) xs (by
      intro ys hy
      exact hf p ys (by omega))
  exact he.trans (prismMapInput M F G (mx p) (my p)
    (fun x=>(hF p x).symm) (fun x=>(hG p x).symm) f xs)

/-- Pullback preserves equivariance at the actual declared length. -/
theorem pullEquiv (F : X → Y) (hF : VertexEquiv mx my F)
    (len : Nat) (f : List Y → A) (hf : EquivariantAt my act len f) :
    EquivariantAt mx act len (fun xs=>f (xs.map F)) := by
  intro p xs hxs
  rw [hf p (xs.map F) (by simpa using hxs)]
  rw [mapSquare xs F (mx p) (my p) F (fun x=>(hF p x).symm)]

variable (m : Nat)

/-- Pullback of a genuine cocycle. -/
def pullCoc (F : X → Y) (hF : VertexEquiv mx my F)
    (f : Cocycle my act m) : Cocycle mx act m :=
  ⟨fun xs=>f.val (xs.map F),by
    constructor
    · exact pullEquiv mx my act F hF (m+1) f.val f.property.1
    · intro xs hxs
      rw [deltaMapInput]
      exact f.property.2 _ (by simpa using hxs)⟩

/-- A degree-specific coboundary witness pulls back to a genuine
equivariant primitive on the source vertex set. -/
theorem pullRel (F : X → Y) (hF : VertexEquiv mx my F)
    {f g : Cocycle my act m} (h : Rel my act m f g) :
    Rel mx act m (pullCoc mx my act m F hF f) (pullCoc mx my act m F hF g) := by
  obtain ⟨t,ht,he⟩ := h
  refine ⟨fun xs=>t (xs.map F),pullEquiv mx my act F hF m t ht,?_⟩
  intro xs hxs
  change f.val (xs.map F)=M.add (g.val (xs.map F))
    (delta M (fun ys=>t (ys.map F)) xs)
  rw [deltaMapInput]
  exact he _ (by simpa using hxs)

/-- Pullback on the actual cohomology quotient. -/
def pullClass (F : X → Y) (hF : VertexEquiv mx my F)
    (a : Cohomology my act m) : Cohomology mx act m :=
  Quotient.liftOn a (fun f=>classOf mx act m (pullCoc mx my act m F hF f))
    (fun _ _ h=>Quotient.sound (pullRel mx my act m F hF h))

def pull (F : X → Y) (hF : VertexEquiv mx my F) :
    ZLinearMap (cohomologyModule my act m) (cohomologyModule mx act m) where
  toFun := pullClass mx my act m F hF
  mapZero := by
    apply classEqAt mx act m
    intro xs _
    rfl
  mapAdd := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro f g
    apply classEqAt mx act m
    intro xs _
    rfl
  mapSmul := by
    intro k a
    refine Quotient.inductionOn a ?_
    intro f
    apply classEqAt mx act m
    intro xs _
    rfl

/-- Any two equivariant maps induce equal pullbacks on the concrete
positive-degree quotient. The primitive is the actual recursive prism
of the given representative, and closedness is used only in degree m+1
of its differential, i.e. on length m+2. -/
theorem pullSame (_hm : 1≤m) (F G : X → Y)
    (hF : VertexEquiv mx my F) (hG : VertexEquiv mx my G)
    (a : Cohomology my act m) :
    (pull mx my act m G hG).toFun a=(pull mx my act m F hF).toFun a := by
  refine Quotient.inductionOn a ?_
  intro f
  apply Quotient.sound
  refine ⟨prism M F G f.val,prismEquiv mx my act F G hF hG m f.val f.property.1,?_⟩
  intro xs hxs
  change f.val (xs.map G)=M.add (f.val (xs.map F)) (delta M (prism M F G f.val) xs)
  have hz : prism M F G (delta M f.val) xs=M.zero := by
    have he := prismCongr M F G (delta M f.val) (fun _=>M.zero) xs (by
      intro ys hy
      exact f.property.2 ys (by omega))
    exact he.trans (prismZero M F G xs)
  have he := prismIdentity M F G f.val xs
  rw [hz,addZero] at he
  rw [he,addSub]

/-- Identity pullback on the actual homogeneous quotient. -/
theorem pullId (a : Cohomology mx act m) :
    (pull mx mx act m id (fun _ _=>rfl)).toFun a=a := by
  refine Quotient.inductionOn a ?_
  intro f
  apply classEqAt mx act m
  intro xs _
  change f.val (xs.map id)=f.val xs
  rw [List.map_id]

/-- Composition of equivariant vertex maps induces the contravariant
composition of their actual quotient pullbacks. -/
theorem pullComp {Z : Type z} (mz : P → Z → Z)
    (F : X → Y) (G : Y → Z)
    (hF : VertexEquiv mx my F) (hG : VertexEquiv my mz G)
    (a : Cohomology mz act m) :
    (pull mx my act m F hF).toFun ((pull my mz act m G hG).toFun a)=
      (pull mx mz act m (fun x=>G (F x)) (fun p x=>by
        change G (F (mx p x))=mz p (G (F x))
        rw [hF,hG])).toFun a := by
  refine Quotient.inductionOn a ?_
  intro f
  apply classEqAt mx act m
  intro xs _
  change f.val ((xs.map F).map G)=f.val (xs.map (fun x=>G (F x)))
  rw [OnClasses.mapComp xs F G (fun x=>G (F x)) (fun _=>rfl)]

/-- Equivariant maps in both directions give inverse comparison maps
on positive-degree classes; the composites need not equal the
vertex identities because the prism supplies the comparison. -/
theorem inverseComparison (hm : 1≤m)
    (F : X → Y) (G : Y → X)
    (hF : VertexEquiv mx my F) (hG : VertexEquiv my mx G) :
    (∀ a, (pull mx my act m F hF).toFun ((pull my mx act m G hG).toFun a)=a) ∧
      (∀ b, (pull my mx act m G hG).toFun ((pull mx my act m F hF).toFun b)=b) := by
  constructor
  · intro a
    let comp := fun x=>G (F x)
    have hc : VertexEquiv mx mx comp := by intro p x; unfold comp; rw [hF,hG]
    calc
      _ = (pull mx mx act m comp hc).toFun a := pullComp mx my act m mx F G hF hG a
      _ = (pull mx mx act m id (fun _ _=>rfl)).toFun a :=
        pullSame mx mx act m hm id comp (fun _ _=>rfl) hc a
      _ = a := pullId mx act m a
  · intro b
    let comp := fun y=>F (G y)
    have hc : VertexEquiv my my comp := by intro p y; unfold comp; rw [hG,hF]
    calc
      _ = (pull my my act m comp hc).toFun b := pullComp my mx act m my G F hG hF b
      _ = (pull my my act m id (fun _ _=>rfl)).toFun b :=
        pullSame my my act m hm id comp (fun _ _=>rfl) hc b
      _ = b := pullId my act m b

/-- In particular P acts only on the first factor of Y×Q. The
projection and insertion at a chosen q0 are equivariant comparison
maps, with inverse pullbacks in every positive degree. -/
def productMove {Q : Type z} (move : P → Y → Y) (p : P) (x : Y × Q) : Y × Q :=
  (move p x.1,x.2)

theorem productComparison {Q : Type z} (q0 : Q) (hm : 1≤m) :
    (∀ a : Cohomology (productMove my) act m,
      (pull (productMove my) my act m Prod.fst (fun _ _=>rfl)).toFun
        ((pull my (productMove my) act m (fun y=>(y,q0)) (fun _ _=>rfl)).toFun a)=a) ∧
    (∀ b : Cohomology my act m,
      (pull my (productMove my) act m (fun y=>(y,q0)) (fun _ _=>rfl)).toFun
        ((pull (productMove my) my act m Prod.fst (fun _ _=>rfl)).toFun b)=b) :=
  inverseComparison (productMove my) my act m hm Prod.fst
    (fun y=>(y,q0)) (fun _ _=>rfl) (fun _ _=>rfl)

#print axioms Prism.negNeg
#print axioms Prism.addSub
#print axioms Prism.deltaSub
#print axioms Prism.prismZero
#print axioms Prism.prismAdd
#print axioms Prism.prismMapValue
#print axioms Prism.prismScalar
#print axioms Prism.prismSub
#print axioms Prism.prismCongr
#print axioms Prism.cancelStep
#print axioms Prism.prismIdentity
#print axioms Prism.mapSquare
#print axioms Prism.prismMapInput
#print axioms Prism.prismEquiv
#print axioms Prism.pullEquiv
#print axioms Prism.pullCoc
#print axioms Prism.pullRel
#print axioms Prism.pullClass
#print axioms Prism.pull
#print axioms Prism.pullSame
#print axioms Prism.pullId
#print axioms Prism.pullComp
#print axioms Prism.inverseComparison
#print axioms Prism.productComparison

end Prism

/-!
# Transfer to the first factor and an explicit lift of fixed classes

Let P act on Y, let the listed Q translations act on the second factor
of Y × Q, and let both act compatibly on the coefficients.  On Y the
complement acts only on coefficients.  Pullback by the projection
intertwines translations already on cochains.  Pullback by a slice
intertwines them on P-classes, where the prism makes it the inverse
of projection pullback.  The slice itself need not be Q-equivariant.

In positive degree, restriction to Y and transfer back satisfy both
identities on actual homogeneous quotients.  Given a P-invariant list
on Y of length e and an inverse of the listed Q-index modulo e, the
image is exactly the fixed classes, with an explicit linear lift.
Neither all global classes being detected by this one restriction
nor any comparison with topological cohomology is claimed.
-/
namespace Compare
open SylowAlignment CocycleTransfer HomogeneousAnnihilation
open HomogeneousClasses OnClasses Prism

universe p q y a

/-- Only actions and the finite translating list are inputs.  The
second vertex coordinate uses the very same translations as the norm.
The index counts the supplied list with multiplicities. -/
structure Data (P : Type p) (Q : Type q) (Y : Type y)
    {A : Type a} (M : ZModule A) where
  finite : TranslatingList Q
  pMove : P → Y → Y
  pAct : P → ZLinearMap M M
  qAct : Q → ZLinearMap M M
  inverse : Q → Q
  moveLaw : ∀ g h t, finite.translate g (finite.translate h t)=
    finite.translate (finite.translate g h) t
  actLaw : ∀ g h v, (qAct g).toFun ((qAct h).toFun v)=
    (qAct (finite.translate g h)).toFun v
  moveInvLeft : ∀ g t, finite.translate (inverse g) (finite.translate g t)=t
  moveInvRight : ∀ g t, finite.translate g (finite.translate (inverse g) t)=t
  actInvLeft : ∀ g v, (qAct (inverse g)).toFun ((qAct g).toFun v)=v
  actInvRight : ∀ g v, (qAct g).toFun ((qAct (inverse g)).toFun v)=v
  actCommute : ∀ r g v, (pAct r).toFun ((qAct g).toFun v)=
    (qAct g).toFun ((pAct r).toFun v)

variable {P : Type p} {Q : Type q} {Y : Type y} {A : Type a}
variable {M : ZModule A} (D : Data P Q Y M)

def Data.small : Actions P Q Y M where
  finite := D.finite
  pMove := D.pMove
  qMove := fun _ t=>t
  pAct := D.pAct
  qAct := D.qAct
  inverse := D.inverse
  moveLaw := fun _ _ _=>rfl
  actLaw := D.actLaw
  moveInvLeft := fun _ _=>rfl
  moveInvRight := fun _ _=>rfl
  actInvLeft := D.actInvLeft
  actInvRight := D.actInvRight
  moveCommute := fun _ _ _=>rfl
  actCommute := D.actCommute

def Data.big : Actions P Q (Y × Q) M where
  finite := D.finite
  pMove := productMove D.pMove
  qMove := fun g t=>(t.1,D.finite.translate g t.2)
  pAct := D.pAct
  qAct := D.qAct
  inverse := D.inverse
  moveLaw := fun g h t=>congrArg (fun s=>(t.1,s)) (D.moveLaw g h t.2)
  actLaw := D.actLaw
  moveInvLeft := fun g t=>congrArg (fun s=>(t.1,s)) (D.moveInvLeft g t.2)
  moveInvRight := fun g t=>congrArg (fun s=>(t.1,s)) (D.moveInvRight g t.2)
  actInvLeft := D.actInvLeft
  actInvRight := D.actInvRight
  moveCommute := fun _ _ _=>rfl
  actCommute := D.actCommute

theorem coeffOnly (g : Q) (f : List Y → A) (ys : List Y) :
    translateFn D.small g f ys=(D.qAct g).toFun (f ys) := by
  change (D.qAct g).toFun (f (ys.map id))=_
  rw [List.map_id]

/-- Projection pullback commutes with Q on arbitrary cochains, not
only on equivariant representatives or classes. -/
theorem upCochain (g : Q) (f : List Y → A) (xs : List (Y × Q)) :
    translateFn D.big g (fun ts=>f (ts.map Prod.fst)) xs=
      translateFn D.small g f (xs.map Prod.fst) := by
  rw [coeffOnly]
  change (D.qAct g).toFun (f ((xs.map (back D.big g)).map Prod.fst))=_
  rw [OnClasses.mapComp xs (back D.big g) Prod.fst Prod.fst (fun _=>rfl)]

variable (m : Nat)

def up : ZLinearMap (localModule D.small m) (localModule D.big m) :=
  pull D.big.pMove D.small.pMove D.pAct m Prod.fst (fun _ _=>rfl)

def down (q0 : Q) : ZLinearMap (localModule D.big m) (localModule D.small m) :=
  pull D.small.pMove D.big.pMove D.pAct m (fun t=>(t,q0)) (fun _ _=>rfl)

theorem upDown (q0 : Q) (hm : 1≤m) (x : LClass D.big m) :
    (up D m).toFun ((down D m q0).toFun x)=x :=
  (productComparison D.pMove D.pAct m q0 hm).1 x

theorem downUp (q0 : Q) (hm : 1≤m) (b : LClass D.small m) :
    (down D m q0).toFun ((up D m).toFun b)=b :=
  (productComparison D.pMove D.pAct m q0 hm).2 b

theorem sliceIndependent (q0 q1 : Q) (hm : 1≤m) (x : LClass D.big m) :
    (down D m q0).toFun x=(down D m q1).toFun x := by
  calc
    _ = (down D m q0).toFun ((up D m).toFun ((down D m q1).toFun x)) := by
      rw [upDown D m q1 hm]
    _ = _ := downUp D m q0 hm _

theorem upAction (g : Q) (b : LClass D.small m) :
    (qAction D.big m g).toFun ((up D m).toFun b)=
      (up D m).toFun ((qAction D.small m g).toFun b) := by
  refine Quotient.inductionOn b ?_
  intro f
  apply classEqAt D.big.pMove D.big.pAct m
  intro xs _
  exact upCochain D g f.val xs

/-- The inverse intertwines on classes by cancelling the projection
pullback.  No equivariance of the slice on cochains is assumed. -/
theorem downAction (q0 : Q) (hm : 1≤m) (g : Q) (x : LClass D.big m) :
    (down D m q0).toFun ((qAction D.big m g).toFun x)=
      (qAction D.small m g).toFun ((down D m q0).toFun x) := by
  calc
    _ = (down D m q0).toFun ((qAction D.big m g).toFun
        ((up D m).toFun ((down D m q0).toFun x))) := by rw [upDown D m q0 hm]
    _ = _ := by rw [upAction,downUp D m q0 hm]

/-- The ambient restriction of a simultaneous class is Q-fixed.  The
representative argument uses equivariance in degree m only. -/
theorem ambientFixed (g : Q) (a : GClass D.big m) :
    (qAction D.big m g).toFun ((res D.big m).toFun a)=(res D.big m).toFun a := by
  refine Quotient.inductionOn a ?_
  intro f
  apply classEqAt D.big.pMove D.big.pAct m
  intro xs hxs
  have h := f.property.1 (Sum.inr g) (xs.map (back D.big g)) (by simpa using hxs)
  change (D.big.qAct g).toFun (f.val (xs.map (back D.big g)))=
    f.val ((xs.map (back D.big g)).map (D.big.qMove g)) at h
  rw [mapBackForward] at h
  exact h

def resY (q0 : Q) : ZLinearMap (globalModule D.big m) (localModule D.small m) :=
  (down D m q0).comp (res D.big m)

def corY : ZLinearMap (localModule D.small m) (globalModule D.big m) :=
  (cor D.big m).comp (up D m)

def Invariant (b : LClass D.small m) : Prop :=
  ∀ g, (qAction D.small m g).toFun b=b

theorem imageFixed (q0 : Q) (hm : 1≤m) (a : GClass D.big m) :
    Invariant D m ((resY D m q0).toFun a) := by
  intro g
  change (qAction D.small m g).toFun ((down D m q0).toFun ((res D.big m).toFun a))=
    (down D m q0).toFun ((res D.big m).toFun a)
  rw [← downAction D m q0 hm,ambientFixed]

theorem resCorY (q0 : Q) (hm : 1≤m) (b : LClass D.small m) :
    (resY D m q0).toFun ((corY D m).toFun b)=
      sumOver (localModule D.small m) D.finite.elements
        (fun g=>(qAction D.small m g).toFun b) := by
  change (down D m q0).toFun
    ((res D.big m).toFun ((cor D.big m).toFun ((up D m).toFun b)))=_
  rw [OnClasses.resCorNorm,mapSumOver]
  apply congrArg (sumOver (localModule D.small m) D.finite.elements)
  funext g
  rw [upAction,downUp D m q0 hm]

theorem corResY (q0 : Q) (hm : 1≤m) (a : GClass D.big m) :
    (corY D m).toFun ((resY D m q0).toFun a)=
      (globalModule D.big m).smul D.finite.index a := by
  change (cor D.big m).toFun
    ((up D m).toFun ((down D m q0).toFun ((res D.big m).toFun a)))=_
  rw [upDown D m q0 hm]
  exact OnClasses.corResIndex D.big m a

theorem resCorFixedY (q0 : Q) (hm : 1≤m) (b : LClass D.small m)
    (hb : Invariant D m b) :
    (resY D m q0).toFun ((corY D m).toFun b)=
      (localModule D.small m).smul D.finite.index b := by
  rw [resCorY D m q0 hm,show (fun g=>(qAction D.small m g).toFun b)=(fun _=>b)
    from funext hb]
  exact sumOverConst _ _ _

/-- A linear map defined everywhere, a right inverse on the fixed part. -/
def liftY (inv : Int) : ZLinearMap (localModule D.small m) (globalModule D.big m) :=
  (scalarMap (globalModule D.big m) inv).comp (corY D m)

theorem liftFixed (q0 : Q) (hm : 1≤m) (orbit : List Y)
    (perm : ∀ r, (orbit.map (D.pMove r)).Perm orbit)
    (inv correction : Int)
    (hinv : inv * D.finite.index=1 + correction * Int.ofNat orbit.length)
    (b : LClass D.small m) (hb : Invariant D m b) :
    (resY D m q0).toFun ((liftY D m inv).toFun b)=b := by
  change (resY D m q0).toFun
    ((globalModule D.big m).smul inv ((corY D m).toFun b))=b
  rw [(resY D m q0).mapSmul,resCorFixedY D m q0 hm b hb]
  exact inverseOnKilled (localModule D.small m) b _ _ inv correction
    (quotientKilled D.pMove D.pAct m hm orbit perm b) hinv

/-- Both transfer identities and a constructive image criterion on
actual homogeneous cohomology.  Fixedness is of classes, not of any
preselected representatives, and the lifting formula is uniform. -/
theorem productTransfer (q0 : Q) (hm : 1≤m) (orbit : List Y)
    (perm : ∀ r, (orbit.map (D.pMove r)).Perm orbit)
    (inv correction : Int)
    (hinv : inv * D.finite.index=1 + correction * Int.ofNat orbit.length) :
    (∀ b : LClass D.small m,
      (resY D m q0).toFun ((corY D m).toFun b)=
        sumOver (localModule D.small m) D.finite.elements
          (fun g=>(qAction D.small m g).toFun b)) ∧
    (∀ a : GClass D.big m, (corY D m).toFun ((resY D m q0).toFun a)=
      (globalModule D.big m).smul D.finite.index a) ∧
    (∀ b : LClass D.small m,
      ((∃ a : GClass D.big m, (resY D m q0).toFun a=b) ↔ Invariant D m b) ∧
      (Invariant D m b ↔
        (resY D m q0).toFun ((globalModule D.big m).smul inv ((corY D m).toFun b))=b)) := by
  refine ⟨resCorY D m q0 hm,corResY D m q0 hm,?_⟩
  intro b
  have h := liftFixed D m q0 hm orbit perm inv correction hinv b
  refine ⟨⟨?_,fun hb=>⟨(liftY D m inv).toFun b,h hb⟩⟩,⟨h,?_⟩⟩
  · rintro ⟨a,rfl⟩
    exact imageFixed D m q0 hm a
  · intro he
    exact he ▸ imageFixed D m q0 hm ((liftY D m inv).toFun b)

#print axioms Compare.Data.small
#print axioms Compare.Data.big
#print axioms Compare.coeffOnly
#print axioms Compare.upCochain
#print axioms Compare.up
#print axioms Compare.down
#print axioms Compare.upDown
#print axioms Compare.downUp
#print axioms Compare.sliceIndependent
#print axioms Compare.upAction
#print axioms Compare.downAction
#print axioms Compare.ambientFixed
#print axioms Compare.resY
#print axioms Compare.corY
#print axioms Compare.Invariant
#print axioms Compare.imageFixed
#print axioms Compare.resCorY
#print axioms Compare.corResY
#print axioms Compare.resCorFixedY
#print axioms Compare.liftY
#print axioms Compare.liftFixed
#print axioms Compare.productTransfer

end Compare


/-!
A common homogeneous model and its product charts.

The group generators used by the product model have a different
type from the symbols in the common model. Instead of assuming a
comparison of cohomology modules, we transport the full list
cochains. The chart identities need only identify the generators
and express each common action as a product on vertices and
coefficients. No homotopy, finiteness or degree restriction is
required for these reindexings.
-/
namespace Charts
open SylowAlignment HomogeneousAnnihilation HomogeneousClasses OnClasses

universe a x y p q g v z

variable {A : Type a} {M : ZModule A}
variable {G : Type g} {X : Type x} {L : Type v} {V : Type z}
variable {P : Type p} {Q : Type q} {Y : Type y}

/-- Actual changes of variables, checked on each acting symbol. -/
structure Chart (mx : G → X → X) (act : G → ZLinearMap M M)
    (D : Compare.Data P Q Y M) where
  pair : X → Y × Q
  join : Y × Q → X
  joinPair : ∀ t, join (pair t) = t
  pairJoin : ∀ t, pair (join t) = t
  lift : ∀ r : Sum P Q, ∃ h : G,
    (∀ t, mx h (join t) = join (bothMove D.big r t)) ∧
    (∀ b, (bothAct D.big r).toFun b = (act h).toFun b)
  factor : ∀ h : G, ∃ i : P, ∃ j : Q,
    (∀ t, D.big.pMove i (D.big.qMove j (pair t)) = pair (mx h t)) ∧
    (∀ b, (act h).toFun b = (D.pAct i).toFun ((D.qAct j).toFun b))

variable {mx : G → X → X} {act : G → ZLinearMap M M}
variable {mv : L → V → V} {av : L → ZLinearMap M M}

/-- Equivariance preservation for pullback; the symbol types may differ. -/
def Transport (mx : G → X → X) (act : G → ZLinearMap M M)
    (mv : L → V → V) (av : L → ZLinearMap M M) (F : X → V) : Prop :=
  ∀ n f, EquivariantAt mv av n f →
    EquivariantAt mx act n (fun xs => f (xs.map F))

variable {D : Compare.Data P Q Y M} (c : Chart mx act D)

theorem joinTransport :
    Transport (bothMove D.big) (bothAct D.big) mx act c.join := by
  intro n f hf r xs hx
  obtain ⟨h, ht, hb⟩ := c.lift r
  rw [hb, hf h (xs.map c.join) (by simpa using hx)]
  rw [Prism.mapSquare xs c.join (bothMove D.big r) (mx h) c.join ht]

theorem pairTransport :
    Transport mx act (bothMove D.big) (bothAct D.big) c.pair := by
  intro n f hf h xs hx
  obtain ⟨i,j,ht,hb⟩ := c.factor h
  rw [hb]
  have hq : (D.qAct j).toFun (f (xs.map c.pair)) =
      f ((xs.map c.pair).map (D.big.qMove j)) :=
    hf (.inr j) (xs.map c.pair) (by simpa using hx)
  have hp : (D.pAct i).toFun (f ((xs.map c.pair).map (D.big.qMove j))) =
      f (((xs.map c.pair).map (D.big.qMove j)).map (D.big.pMove i)) :=
    hf (.inl i) ((xs.map c.pair).map (D.big.qMove j)) (by simpa using hx)
  rw [hq,hp]
  rw [OnClasses.mapComp (xs.map c.pair) (D.big.qMove j) (D.big.pMove i)
    (fun t => D.big.pMove i (D.big.qMove j t)) (fun _ => rfl)]
  rw [Prism.mapSquare xs c.pair (mx h)
    (fun t => D.big.pMove i (D.big.qMove j t)) c.pair ht]

variable {F : X → V} (hf : Transport mx act mv av F) (m : Nat)

def reindexCoc (T : Transport mx act mv av F) (f : Cocycle mv av m) :
    Cocycle mx act m :=
  ⟨fun xs => f.val (xs.map F), by
    constructor
    · exact T (m+1) f.val f.property.1
    · intro xs hx
      rw [deltaMapInput]
      exact f.property.2 _ (by simpa using hx)⟩

theorem reindexRel {f g : Cocycle mv av m} (h : Rel mv av m f g) :
    Rel mx act m (reindexCoc m hf f) (reindexCoc m hf g) := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨fun xs => u (xs.map F), hf m u hu, ?_⟩
  intro xs hx
  change f.val (xs.map F) = M.add (g.val (xs.map F))
    (delta M (fun ys => u (ys.map F)) xs)
  rw [deltaMapInput]
  exact he _ (by simpa using hx)

def reindexClass (T : Transport mx act mv av F) (a : Cohomology mv av m) :
    Cohomology mx act m :=
  Quotient.liftOn a (fun f => classOf mx act m (reindexCoc m T f))
    (fun _ _ h => Quotient.sound (reindexRel T m h))

def reindex (T : Transport mx act mv av F) :
    ZLinearMap (cohomologyModule mv av m) (cohomologyModule mx act m) where
  toFun := reindexClass m T
  mapZero := by
    apply classEqAt mx act m
    intro xs _
    rfl
  mapAdd := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro f g
    apply classEqAt mx act m
    intro xs _
    rfl
  mapSmul := by
    intro k a
    refine Quotient.inductionOn a ?_
    intro f
    apply classEqAt mx act m
    intro xs _
    rfl

theorem reindexInverse {B : V → X} (hb : Transport mv av mx act B)
    (h : ∀ t, B (F t) = t) (a : Cohomology mx act m) :
    (reindex m hf).toFun ((reindex m hb).toFun a) = a := by
  refine Quotient.inductionOn a ?_
  intro f
  apply classEqAt mx act m
  intro xs _
  change f.val ((xs.map F).map B) = f.val xs
  rw [OnClasses.mapComp xs F B id h, List.map_id]

def forward (C : Chart mx act D) (n : Nat) :
    ZLinearMap (cohomologyModule mx act n) (globalModule D.big n) :=
  reindex n (joinTransport C)

def backward (C : Chart mx act D) (n : Nat) :
    ZLinearMap (globalModule D.big n) (cohomologyModule mx act n) :=
  reindex n (pairTransport C)

theorem backForward (a : Cohomology mx act m) :
    (backward c m).toFun ((forward c m).toFun a) = a :=
  reindexInverse (pairTransport c) m (joinTransport c) c.joinPair a

theorem forwardBack (a : GClass D.big m) :
    (forward c m).toFun ((backward c m).toFun a) = a :=
  reindexInverse (joinTransport c) m (pairTransport c) c.pairJoin a

#print axioms Charts.Transport
#print axioms Charts.joinTransport
#print axioms Charts.pairTransport
#print axioms Charts.reindexCoc
#print axioms Charts.reindexRel
#print axioms Charts.reindexClass
#print axioms Charts.reindex
#print axioms Charts.reindexInverse
#print axioms Charts.forward
#print axioms Charts.backward
#print axioms Charts.backForward
#print axioms Charts.forwardBack
end Charts


/-!
# Integer weights for simultaneous transfer

On a list without repetitions the recursively constructed coefficients
express the gcd of all indices.  For the indices obtained by omitting
one factor of a pairwise coprime family, that gcd equals one and each
omitted factor divides every other index.  This is a calculation from
the supplied list of sizes, not a construction of Sylow subgroups.
-/
namespace Weights
open SylowAlignment
universe i
variable {I : Type i}

def familyGcd (xs : List I) (d : I → Nat) : Nat :=
  xs.foldr (fun j r => Nat.gcd (d j) r) 0

def coeff [DecidableEq I] : List I → (I → Nat) → I → Int
  | [], _, _ => 0
  | j :: ys, d, k =>
      let pair := Nat.extendedGcd (d j) (familyGcd ys d)
      if k = j then pair.coeffA else pair.coeffB * coeff ys d k

theorem scaleTail (xs : List I) (d : I → Nat)
    (f g : I → Int) (b : Int) (he : ∀ j, j ∈ xs → f j = b * g j) :
    intSum xs (fun j => f j * Int.ofNat (d j)) =
      b * intSum xs (fun j => g j * Int.ofNat (d j)) := by
  induction xs with
  | nil => rw [intSum, intSum, Int.mul_zero]
  | cons j ys ih =>
    rw [intSum, intSum, Int.mul_add, he j (by simp), Int.mul_assoc,
      ih (fun k hk => he k (List.mem_cons_of_mem j hk))]

theorem coeffGcd [DecidableEq I] (xs : List I) (d : I → Nat)
    (hn : xs.Nodup) :
    intSum xs (fun j => coeff xs d j * Int.ofNat (d j)) =
      Int.ofNat (familyGcd xs d) := by
  induction xs with
  | nil => rfl
  | cons j ys ih =>
    obtain ⟨hj,hy⟩ := List.nodup_cons.mp hn
    let pair := Nat.extendedGcd (d j) (familyGcd ys d)
    have he : ∀ k, k ∈ ys → coeff (j :: ys) d k =
        pair.coeffB * coeff ys d k := by
      intro k hk
      have h : k ≠ j := by
        intro e
        subst k
        exact hj hk
      rw [coeff, ite_eq_right h]
    have head : coeff (j :: ys) d j = pair.coeffA := by rw [coeff, ite_eq_left rfl]
    rw [intSum, head, scaleTail ys d _ _ _ he, ih hy, Int.mul_comm pair.coeffA,
      Int.mul_comm pair.coeffB]
    exact (Nat.extendedGcd_bezout (d j) (familyGcd ys d)).symm

theorem bezout (xs : List I) (d : I → Nat) (hn : xs.Nodup)
    (h : familyGcd xs d = 1) :
    ∃ β : I → Int, intSum xs (fun i => β i * Int.ofNat (d i)) = 1 := by
  classical
  exact ⟨coeff xs d, by rw [coeffGcd xs d hn, h]; rfl⟩

theorem gcdDvd (xs : List I) (d : I → Nat) (i : I)
    (hi : i ∈ xs) : familyGcd xs d ∣ d i := by
  induction xs with
  | nil => simp at hi
  | cons j ys ih =>
    change Nat.gcd (d j) (familyGcd ys d) ∣ d i
    rcases List.mem_cons.mp hi with h | h
    · rw [h]
      exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih h)

theorem factorDvd (xs : List I) (e : I → Nat) (i : I)
    (hi : i ∈ xs) : e i ∣ (xs.map e).prod := by
  induction xs with
  | nil => simp at hi
  | cons j ys ih =>
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with h | h
    · rw [h]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem coprimeProd (xs : List I) (e : I → Nat) (k : Nat)
    (h : ∀ i, i ∈ xs → Nat.Coprime k (e i)) :
    Nat.Coprime k (xs.map e).prod := by
  induction xs with
  | nil => exact Nat.coprime_one_right k
  | cons i ys ih =>
    rw [List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul_right (ih (fun j hj => h j (List.mem_cons_of_mem i hj)))

theorem gcdOne [DecidableEq I] (xs : List I) (e d : I → Nat)
    (hn : xs.Nodup) (hne : xs ≠ [])
    (hp : ∀ i j, i ≠ j → Nat.Coprime (e i) (e j))
    (hd : ∀ i, d i = ((xs.erase i).map e).prod) : familyGcd xs d = 1 := by
  let g := familyGcd xs d
  have hge : ∀ i, i ∈ xs → Nat.Coprime g (e i) := by
    intro i hi
    have hed : Nat.Coprime (e i) (d i) := by
      rw [hd i]
      apply coprimeProd
      intro j hj
      exact hp i j (Ne.symm (hn.mem_erase_iff.mp hj).1)
    apply Nat.gcd_eq_one_iff.mpr
    intro c hc h
    exact Nat.gcd_eq_one_iff.mp hed.gcd_eq_one c h (Nat.dvd_trans hc (gcdDvd xs d i hi))
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil xs hne
  have hgd : Nat.Coprime g (d i) := by
    rw [hd i]
    exact coprimeProd _ e g (fun j hj => hge j (List.mem_of_mem_erase hj))
  exact (Nat.gcd_eq_left (gcdDvd xs d i hi)).symm.trans hgd.gcd_eq_one

theorem complements [DecidableEq I] (xs : List I) (e d : I → Nat)
    (hn : xs.Nodup) (hne : xs ≠ []) (hall : ∀ i, i ∈ xs)
    (hp : ∀ i j, i ≠ j → Nat.Coprime (e i) (e j))
    (hd : ∀ i, d i = ((xs.erase i).map e).prod) :
    (∃ β : I → Int, intSum xs (fun i => β i * Int.ofNat (d i)) = 1) ∧
    (∀ i j, i ≠ j → e i ∣ d j) := by
  refine ⟨bezout xs d hn (gcdOne xs e d hn hne hp hd), ?_⟩
  intro i j hij
  rw [hd j]
  exact factorDvd _ e i (hn.mem_erase_iff.mpr ⟨hij, hall i⟩)

end Weights

#print axioms Weights.familyGcd
#print axioms Weights.coeff
#print axioms Weights.scaleTail
#print axioms Weights.coeffGcd
#print axioms Weights.bezout
#print axioms Weights.gcdDvd
#print axioms Weights.factorDvd
#print axioms Weights.coprimeProd
#print axioms Weights.gcdOne
#print axioms Weights.complements


/-!
# Joint restriction in the positive-degree quotient model

Each slot includes a linear identification of the common ambient group
with a homogeneous product model. The comparison of these presentations
with a given geometric problem is an input; the transfer identities,
annihilation on each local quotient, and mixed vanishing are not inputs.
A single integer combination of the indices equal to one is used both
for local averaging and for global reconstruction.
-/
namespace Joint
open SylowAlignment OnClasses HomogeneousClasses

universe a v i p q y
variable {A : Type a} {V : Type v} {I : Type i}

/-- A subgroup in a product presentation. The translation list belongs
to the complement, while the vertex list belongs to the subgroup. -/
structure Slot (M : ZModule A) (G : ZModule V) (m : Nat) where
  P : Type p
  Q : Type q
  Y : Type y
  data : Compare.Data P Q Y M
  base : Q
  orbit : List Y
  perm : ∀ r, (orbit.map (data.pMove r)).Perm orbit
  into : ZLinearMap G (globalModule data.big m)
  out : ZLinearMap (globalModule data.big m) G
  outIn : ∀ z, out.toFun (into.toFun z) = z
  inOut : ∀ z, into.toFun (out.toFun z) = z

variable {M : ZModule A} {G : ZModule V} {m : Nat}
namespace Slot
variable (S : Slot M G m)

def d : Int := S.data.finite.index
def e : Int := Int.ofNat S.orbit.length
abbrev L := LClass S.data.small m
abbrev B : ZModule S.L := localModule S.data.small m
def stable (b : S.L) : Prop := Compare.Invariant S.data m b
def take : ZLinearMap G S.B :=
  (Compare.resY S.data m S.base).comp S.into
def send : ZLinearMap S.B G :=
  S.out.comp (Compare.corY S.data m)

theorem killed (hm : 1≤m) (b : S.L) : S.B.smul S.e b = S.B.zero :=
  quotientKilled S.data.pMove S.data.pAct m hm S.orbit S.perm b

theorem fixed (hm : 1≤m) (z : V) : S.stable (S.take.toFun z) :=
  Compare.imageFixed S.data m S.base hm (S.into.toFun z)

theorem reverse (hm : 1≤m) (z : V) :
    S.send.toFun (S.take.toFun z) = G.smul S.d z := by
  change S.out.toFun ((Compare.corY S.data m).toFun
    ((Compare.resY S.data m S.base).toFun (S.into.toFun z))) = _
  rw [Compare.corResY S.data m S.base hm, S.out.mapSmul, S.outIn]
  rfl

theorem forward (hm : 1≤m) (b : S.L) :
    S.take.toFun (S.send.toFun b) = sumOver S.B S.data.finite.elements
      (fun g => (qAction S.data.small m g).toFun b) := by
  change (Compare.resY S.data m S.base).toFun
    (S.into.toFun (S.out.toFun ((Compare.corY S.data m).toFun b))) = _
  rw [S.inOut]
  exact Compare.resCorY S.data m S.base hm b

theorem diag (hm : 1≤m) (b : S.L) (hb : S.stable b) :
    S.take.toFun (S.send.toFun b) = S.B.smul S.d b := by
  rw [S.forward hm, show (fun g => (qAction S.data.small m g).toFun b) =
    (fun _ => b) from funext hb]
  exact sumOverConst _ _ _

end Slot

variable (D : I → Slot M G m) (xs : List I)
variable (hn : xs.Nodup) (hall : ∀ i, i ∈ xs) (hm : 1≤m)
variable (β : I → Int) (hβ : intSum xs (fun i => β i * (D i).d) = 1)
variable (hdiv : ∀ i j, i ≠ j → (D i).e ∣ (D j).d)

/-- The same sum acts as the identity on any integer module. -/
theorem partition {W : Type p} (N : ZModule W) (x : W)
    (h : intSum xs (fun i => β i * (D i).d) = 1) :
    sumOver N xs (fun i => N.smul (β i * (D i).d) x) = x := by
  rw [← sumOverSmul N xs (fun i => β i * (D i).d), h, N.oneSmul]

include hm hdiv in
theorem off (i j : I) (hij : i ≠ j) (a : (D i).L) :
    (D i).B.smul (D j).d a = (D i).B.zero := by
  obtain ⟨r, hr⟩ := hdiv i j hij
  rw [hr, Int.mul_comm, (D i).B.mulSmul, (D i).killed hm, (D i).B.smulZero]

include hn hall hm hβ hdiv in
theorem localId (j : I) (b : (D j).L) :
    (D j).B.smul (β j) ((D j).B.smul (D j).d b) = b := by
  have h := partition D xs β (D j).B b hβ
  rw [sumOverSingle _ xs _ j (hall j) hn] at h
  · rw [← (D j).B.mulSmul]
    exact h
  · intro i hij
    rw [(D j).B.mulSmul, off D hm hdiv j i (Ne.symm hij), (D j).B.smulZero]

include hn hall hm hβ hdiv in
theorem cross (i j : I) (hij : i ≠ j) (b : (D i).L) :
    (D j).take.toFun ((D i).send.toFun b) = (D j).B.zero := by
  rw [← localId D xs hn hall hm β hβ hdiv i b,
    (D i).send.mapSmul, (D i).send.mapSmul,
    (D j).take.mapSmul, (D j).take.mapSmul,
    off D hm hdiv j i (Ne.symm hij), (D j).B.smulZero]


/-- The restrictions are viewed as a tuple of invariant local classes. -/
def restrictAll (hm : 1≤m) (z : V) : (i : I) → {b : (D i).L // (D i).stable b} :=
  fun i => ⟨(D i).take.toFun z, (D i).fixed hm z⟩

/-- Explicit inverse: one list sum of weighted transfers. -/
def assemble (b : (i : I) → {x : (D i).L // (D i).stable x}) : V :=
  sumOver G xs (fun i => G.smul (β i) ((D i).send.toFun (b i).val))

include hm hβ in
theorem recover (z : V) : assemble D xs β (restrictAll D hm z) = z := by
  unfold assemble
  have h : (fun i => G.smul (β i)
        ((D i).send.toFun (restrictAll D hm z i).val)) =
      (fun i => G.smul (β i * (D i).d) z) := by
    funext i
    change G.smul (β i) ((D i).send.toFun ((D i).take.toFun z)) = _
    rw [(D i).reverse hm, G.mulSmul]
  rw [h]
  exact partition D xs β G z hβ

include hn hall hm hβ hdiv in
theorem realize (b : (i : I) → {x : (D i).L // (D i).stable x}) :
    restrictAll D hm (assemble D xs β b) = b := by
  funext j
  apply Subtype.ext
  change (D j).take.toFun (assemble D xs β b) = (b j).val
  unfold assemble
  rw [mapSumOver, sumOverSingle _ xs _ j (hall j) hn]
  · rw [(D j).take.mapSmul, (D j).diag hm _ (b j).property]
    exact localId D xs hn hall hm β hβ hdiv j _
  · intro i hij
    rw [(D j).take.mapSmul, cross D xs hn hall hm β hβ hdiv i j hij,
      (D j).B.smulZero]

/- No off-diagonal divisibility is needed for joint injectivity. -/
include hm hβ in
theorem detect (z w : V) (heq : ∀ i, (D i).take.toFun z = (D i).take.toFun w) :
    z = w := by
  have h : restrictAll D hm z = restrictAll D hm w := by
    funext i
    exact Subtype.ext (heq i)
  exact (recover D xs hm β hβ z).symm.trans
    ((congrArg (assemble D xs β) h).trans (recover D xs hm β hβ w))

/-- A local choice is only specified modulo an additive subgroup.
The coset is preserved at the chosen representative: its translates
differ from it by the given subgroup elements. No fixed representative
is part of these data. -/
structure Choice (S : Slot M G m) where
  J : S.L → Prop
  jZero : J S.B.zero
  jAdd : ∀ x y, J x → J y → J (S.B.add x y)
  jScale : ∀ n x, J x → J (S.B.smul n x)
  a : S.L
  delta : S.Q → S.L
  deltaIn : ∀ g, J (delta g)
  law : ∀ g, (qAction S.data.small m g).toFun a = S.B.add a (delta g)

def averaged (hm : 1≤m) (C : (i : I) → Choice (D i)) (i : I) :
    {x : (D i).L // (D i).stable x} :=
  let z := G.smul (β i) ((D i).send.toFun (C i).a)
  ⟨(D i).take.toFun z, (D i).fixed hm z⟩

include hn hall hm hβ hdiv in
theorem coset (C : (i : I) → Choice (D i)) (i : I) :
    ∃ j, (C i).J j ∧ (averaged D β hm C i).val = (D i).B.add (C i).a j := by
  let s := sumOver (D i).B (D i).data.finite.elements (C i).delta
  have hs : (C i).J s :=
    sumOverSubgroup (D i).B (C i).J (C i).jZero (C i).jAdd
      (D i).data.finite.elements (C i).delta (C i).deltaIn
  refine ⟨(D i).B.smul (β i) s, (C i).jScale _ _ hs, ?_⟩
  change (D i).take.toFun (G.smul (β i) ((D i).send.toFun (C i).a)) = _
  have hact : (fun g => (qAction (D i).data.small m g).toFun (C i).a) =
      (fun g => (D i).B.add (C i).a ((C i).delta g)) := funext (C i).law
  rw [(D i).take.mapSmul, (D i).forward hm, hact, sumOverAdd,
    sumOverConst, (D i).B.smulAdd]
  exact congrArg (fun x => (D i).B.add x ((D i).B.smul (β i) s))
    (localId D xs hn hall hm β hβ hdiv i (C i).a)

include hn hall hm hβ hdiv in
theorem align (C : (i : I) → Choice (D i)) :
    ∀ i, ∃ j, (C i).J j ∧
      (D i).take.toFun (assemble D xs β (averaged D β hm C)) =
        (D i).B.add (C i).a j := by
  intro i
  change ∃ j, (C i).J j ∧ (restrictAll D hm
    (assemble D xs β (averaged D β hm C)) i).val = (D i).B.add (C i).a j
  rw [realize D xs hn hall hm β hβ hdiv]
  exact coset D xs hn hall hm β hβ hdiv C i

include hn hall hm hβ hdiv in
theorem assembly :
    (∀ z, assemble D xs β (restrictAll D hm z) = z) ∧
    (∀ b, restrictAll D hm (assemble D xs β b) = b) ∧
    (∀ C : (i : I) → Choice (D i), ∀ i, ∃ j, (C i).J j ∧
      (D i).take.toFun (assemble D xs β (averaged D β hm C)) =
        (D i).B.add (C i).a j) :=
  ⟨recover D xs hm β hβ, realize D xs hn hall hm β hβ hdiv,
    align D xs hn hall hm β hβ hdiv⟩

end Joint

#print axioms Joint.Slot.d
#print axioms Joint.Slot.e
#print axioms Joint.Slot.L
#print axioms Joint.Slot.B
#print axioms Joint.Slot.stable
#print axioms Joint.Slot.take
#print axioms Joint.Slot.send
#print axioms Joint.Slot.killed
#print axioms Joint.Slot.fixed
#print axioms Joint.Slot.reverse
#print axioms Joint.Slot.forward
#print axioms Joint.Slot.diag
#print axioms Joint.partition
#print axioms Joint.off
#print axioms Joint.localId
#print axioms Joint.cross
#print axioms Joint.restrictAll
#print axioms Joint.assemble
#print axioms Joint.recover
#print axioms Joint.realize
#print axioms Joint.detect
#print axioms Joint.averaged
#print axioms Joint.coset
#print axioms Joint.align
#print axioms Joint.assembly


/-!
# From product charts and factor sizes to simultaneous comparison

The common domain here is the homogeneous quotient on X.  No maps
on cohomology, transfer identities, modular inverses or joint lifting
properties have to be supplied. The factor charts, permutation data,
cardinalities and coprimality are input. This is not an identification
of the quotient model with a space of sections.
-/
namespace ProductAssembly
open SylowAlignment OnClasses HomogeneousClasses
universe g x a p q y i

variable {G : Type g} {X : Type x} {A : Type a} {M : ZModule A}
variable {mx : G → X → X} {act : G → ZLinearMap M M}
variable {I : Type i}

/-- One factor, before passing to cohomology. -/
structure Factor (mx : G → X → X) (act : G → ZLinearMap M M) where
  P : Type p
  Q : Type q
  Y : Type y
  data : Compare.Data P Q Y M
  base : Q
  orbit : List Y
  perm : ∀ r, (orbit.map (data.pMove r)).Perm orbit
  chart : Charts.Chart mx act data

def slot (m : Nat) (F : Factor mx act) : Joint.Slot M (cohomologyModule mx act m) m where
  P := F.P
  Q := F.Q
  Y := F.Y
  data := F.data
  base := F.base
  orbit := F.orbit
  perm := F.perm
  into := Charts.forward F.chart m
  out := Charts.backward F.chart m
  outIn := Charts.backForward F.chart m
  inOut := Charts.forwardBack F.chart m

variable [DecidableEq I] (F : I → Factor mx act) (xs : List I)
  (hn : xs.Nodup) (hne : xs ≠ []) (hall : ∀ j, j ∈ xs)
  (hp : ∀ i j, i ≠ j → Nat.Coprime (F i).orbit.length (F j).orbit.length)
  (hd : ∀ i, (F i).data.finite.elements.length =
    ((xs.erase i).map (fun j => (F j).orbit.length)).prod)
  (m : Nat) (hm : 1 ≤ m)

def weights : I → Int :=
  Weights.coeff xs (fun i => (F i).data.finite.elements.length)

include hn hne hp hd in
theorem weightSum :
    intSum xs (fun j => weights F xs j * (slot m (F j)).d) = 1 := by
  let e := fun i => (F i).orbit.length
  let d := fun i => (F i).data.finite.elements.length
  have eq : ∀ j, (slot m (F j)).d = Int.ofNat (d j) :=
    fun j => CocycleTransfer.indexLength (F j).data.finite
  have a := Weights.coeffGcd xs d hn
  rw [Weights.gcdOne xs e d hn hne hp hd] at a
  simp only [eq]
  exact a

include hn hall hd in
theorem otherIndex (i j : I) (hij : i ≠ j) :
    (slot m (F i)).e ∣ (slot m (F j)).d := by
  change Int.ofNat (F i).orbit.length ∣ (F j).data.finite.index
  rw [CocycleTransfer.indexLength, hd j]
  exact Int.ofNat_dvd.mpr (Weights.factorDvd _ (fun k => (F k).orbit.length)
    i (hn.mem_erase_iff.mpr ⟨hij, hall i⟩))

open Joint
include hn hne hall hp hd hm in
/-- In positive degree the joint restrictions and the computed weighted
transfers give inverse functions on the homogeneous quotients and the
product of fixed parts. Invariant cosets admit one simultaneous choice;
the class for a tuple of cosets need not be unique. -/
theorem simultaneous :
    let D := fun j => slot m (F j)
    let β := weights F xs
    (∀ z, assemble D xs β (restrictAll D hm z) = z) ∧
    (∀ b, restrictAll D hm (assemble D xs β b) = b) ∧
    (∀ C : (i : I) → Choice (D i), ∀ i, ∃ j, (C i).J j ∧
      (D i).take.toFun (assemble D xs β (averaged D β hm C)) =
        (D i).B.add (C i).a j) := by
  exact Joint.assembly (fun j => slot m (F j)) xs hn hall hm (weights F xs)
    (weightSum F xs hn hne hp hd m) (otherIndex F xs hn hall hd m)

end ProductAssembly

#print axioms ProductAssembly.slot
#print axioms ProductAssembly.weights
#print axioms ProductAssembly.weightSum
#print axioms ProductAssembly.otherIndex
#print axioms ProductAssembly.simultaneous

/-!
# Components via lower arrows and additive translation

The lower paths supply the operations of a groupoid and an additive
label. We need only the displayed laws on the labels, not equality of
parallel paths. In these coordinates an upper arrow is a lower arrow
whose label translates the incoming coordinate to the outgoing one.
The connection of this model with actual spaces remains external.
-/
namespace LoopAssembly
open SylowAlignment OnClasses HomogeneousClasses
universe l o e a v g x i

structure Paths {L : Type l} (B : ZModule L) where
  Obj : Type o
  Arr : Obj → Obj → Type e
  unit : (u : Obj) → Arr u u
  comp : {u v w : Obj} → Arr u v → Arr v w → Arr u w
  rev : {u v : Obj} → Arr u v → Arr v u
  label : {u v : Obj} → Arr u v → L
  unitLabel : ∀ u, label (unit u) = B.zero
  compLabel : ∀ {u v w} (f : Arr u v) (h : Arr v w),
    label (comp f h) = B.add (label f) (label h)
  revLabel : ∀ {u v} (f : Arr u v), label (rev f) = B.smul (-1) (label f)

namespace Paths
variable {L : Type l} {B : ZModule L} (D : Paths B)

def Related (x y : D.Obj × L) : Prop :=
  ∃ f : D.Arr x.1 y.1, y.2 = B.add x.2 (D.label f)

def Loop (u : D.Obj) (a : L) : Prop :=
  ∃ f : D.Arr u u, D.label f = a

end Paths

variable {A : Type a} {V : Type v} {M : ZModule A} {G : ZModule V} {m : Nat}

/-- Invariance of a component is not invariance of a particular lift.
Only at the chosen lower origin must the deck map be linear in the
chosen coordinates. We use no composition law on the full deck maps. -/
structure Datum (S : Joint.Slot M G m) where
  paths : Paths.{_,o,e} S.B
  origin : paths.Obj
  target : paths.Obj × S.L
  lower : Nonempty (paths.Arr target.1 origin)
  deck : S.Q → (paths.Obj × S.L) → (paths.Obj × S.L)
  preserves : ∀ q x y, paths.Related x y → paths.Related (deck q x) (deck q y)
  linear : ∀ q a, deck q (origin, a) = (origin, (qAction S.data.small m q).toFun a)
  invariant : ∀ q, paths.Related target (deck q target)

namespace Datum
variable {S : Joint.Slot M G m} (T : Datum S)

def Hit (a : S.L) : Prop := T.paths.Related T.target (T.origin, a)

end Datum
end LoopAssembly

namespace LoopAssembly
open SylowAlignment OnClasses HomogeneousClasses CocycleTransfer
universe l a v

namespace Paths
variable {L : Type l} {B : ZModule L} (D : Paths B)

theorem relatedRefl (x : D.Obj × L) : D.Related x x := by
  refine ⟨D.unit x.1, ?_⟩
  rw [D.unitLabel, addZero]

theorem relatedSymm {x y : D.Obj × L} (h : D.Related x y) : D.Related y x := by
  obtain ⟨f, hf⟩ := h
  refine ⟨D.rev f, ?_⟩
  rw [D.revLabel, hf, B.addAssoc, addNeg, addZero]

theorem relatedTrans {x y z : D.Obj × L} (h : D.Related x y) (k : D.Related y z) :
    D.Related x z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  refine ⟨D.comp f g, ?_⟩
  rw [D.compLabel, ← B.addAssoc, ← hf, ← hg]

theorem loopZero (u : D.Obj) : D.Loop u B.zero :=
  ⟨D.unit u, D.unitLabel u⟩

theorem loopAdd (u : D.Obj) (x y : L) (hx : D.Loop u x) (hy : D.Loop u y) :
    D.Loop u (B.add x y) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨D.comp f g, D.compLabel f g⟩

theorem loopNeg (u : D.Obj) (x : L) (hx : D.Loop u x) :
    D.Loop u (B.smul (-1) x) := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨D.rev f, D.revLabel f⟩

theorem loopNat (u : D.Obj) (n : Nat) (x : L) (hx : D.Loop u x) :
    D.Loop u (B.smul (Int.ofNat n) x) := by
  induction n with
  | zero =>
    change D.Loop u (B.smul 0 x)
    rw [B.zeroSmul]
    exact D.loopZero u
  | succ k ih =>
    rw [show Int.ofNat (k+1) = Int.ofNat k + 1 by rfl, B.addSmul, B.oneSmul]
    exact D.loopAdd u _ _ ih hx

theorem loopScale (u : D.Obj) (n : Int) (x : L) (hx : D.Loop u x) :
    D.Loop u (B.smul n x) := by
  cases n with
  | ofNat k => exact D.loopNat u k x hx
  | negSucc k =>
    have eq : Int.negSucc k = (-1) * Int.ofNat (k+1) := by
      rw [Int.neg_mul, Int.one_mul]
      rfl
    rw [eq, B.mulSmul]
    exact D.loopNeg u _ (D.loopNat u (k+1) x hx)

/-- The image of the lower loops is exactly the ambiguity among upper
coordinates above one base point, with no choice of a loop witness. -/
theorem relatedIff (u : D.Obj) (a b : L) :
    D.Related (u, a) (u, b) ↔ ∃ j, D.Loop u j ∧ b = B.add a j := by
  constructor
  · rintro ⟨f, h⟩
    exact ⟨D.label f, ⟨f, rfl⟩, h⟩
  · rintro ⟨j, ⟨f, rfl⟩, h⟩
    exact ⟨f, h⟩

theorem zeroIff (u : D.Obj) (a : L) : D.Related (u, B.zero) (u, a) ↔ D.Loop u a := by
  rw [D.relatedIff]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [h, B.zeroAdd]
    exact hj
  · intro ha
    exact ⟨a, ha, (B.zeroAdd a).symm⟩

theorem transport (t : D.Obj × L) (u : D.Obj) (f : D.Arr t.1 u) :
    D.Related t (u, B.add t.2 (D.label f)) :=
  ⟨f, rfl⟩

/-- Every transported representative yields the same description of
the target component, even if the target lies over a different object. -/
theorem componentIff (t : D.Obj × L) (u : D.Obj) (a b : L)
    (h : D.Related t (u, a)) :
    D.Related t (u, b) ↔ ∃ j, D.Loop u j ∧ b = B.add a j := by
  rw [← D.relatedIff]
  exact ⟨fun k => D.relatedTrans (D.relatedSymm h) k, fun k => D.relatedTrans h k⟩

end Paths

variable {A : Type a} {V : Type v} {M : ZModule A} {G : ZModule V} {m : Nat}

/-- In the small chart, the complementary action has its genuine
left inverse on the homogeneous cohomology quotient. -/
theorem smallInverse (S : Joint.Slot M G m) (q : S.Q) (x : S.L) :
    (qAction S.data.small m (S.data.inverse q)).toFun
      ((qAction S.data.small m q).toFun x) = x := by
  refine Quotient.inductionOn x ?_
  intro f
  apply classEqAt S.data.small.pMove S.data.small.pAct m
  intro xs _
  change translateFn S.data.small (S.data.inverse q)
    (translateFn S.data.small q f.val) xs = f.val xs
  rw [Compare.coeffOnly, Compare.coeffOnly, S.data.actInvLeft]

namespace Datum
variable {S : Joint.Slot M G m} (T : Datum S)

theorem hitExists : ∃ a, T.Hit a := by
  obtain ⟨f⟩ := T.lower
  exact ⟨_, T.paths.transport T.target T.origin f⟩

theorem hitTranslate (q : S.Q) (a : S.L) (ha : T.Hit a) :
    T.Hit ((qAction S.data.small m q).toFun a) := by
  have h := T.preserves q T.target (T.origin, a) ha
  rw [T.linear] at h
  exact T.paths.relatedTrans (T.invariant q) h

/-- The loop subgroup is stable. We use only the effect of the deck
maps on upper arrows and the linear formula at the chosen origin. -/
theorem loopTranslate (q : S.Q) (a : S.L) (ha : T.paths.Loop T.origin a) :
    T.paths.Loop T.origin ((qAction S.data.small m q).toFun a) := by
  have h := T.preserves q (T.origin, S.B.zero) (T.origin, a)
    ((T.paths.zeroIff T.origin a).mpr ha)
  rw [T.linear, T.linear, (qAction S.data.small m q).mapZero] at h
  exact (T.paths.zeroIff T.origin _).mp h

theorem loopStable (q : S.Q) (a : S.L) :
    T.paths.Loop T.origin ((qAction S.data.small m q).toFun a) ↔
      T.paths.Loop T.origin a := by
  refine ⟨?_, T.loopTranslate q a⟩
  intro h
  have h' := T.loopTranslate (S.data.inverse q) _ h
  rw [smallInverse S q] at h'
  exact h'

theorem componentStable (q : S.Q) (a : S.L) :
    T.Hit ((qAction S.data.small m q).toFun a) ↔ T.Hit a := by
  refine ⟨?_, T.hitTranslate q a⟩
  intro h
  have h' := T.hitTranslate (S.data.inverse q) _ h
  rw [smallInverse S q] at h'
  exact h'

noncomputable def rep : S.L := Classical.choose T.hitExists

theorem repHit : T.Hit T.rep := Classical.choose_spec T.hitExists

theorem hitIff (a : S.L) :
    T.Hit a ↔ ∃ j, T.paths.Loop T.origin j ∧ a = S.B.add T.rep j :=
  T.paths.componentIff T.target T.origin T.rep a T.repHit

theorem translated (q : S.Q) :
    ∃ j, T.paths.Loop T.origin j ∧ (qAction S.data.small m q).toFun T.rep = S.B.add T.rep j :=
  (T.hitIff _).mp (T.hitTranslate q _ T.repHit)

/-- The coset inputs to the cohomological assembly theorem are *derived*
from paths and deck maps, not extra data on the chosen target. -/
noncomputable def choice : Joint.Choice S where
  J := T.paths.Loop T.origin
  jZero := T.paths.loopZero T.origin
  jAdd := T.paths.loopAdd T.origin
  jScale := T.paths.loopScale T.origin
  a := T.rep
  delta := fun q => Classical.choose (T.translated q)
  deltaIn := fun q => (Classical.choose_spec (T.translated q)).1
  law := fun q => (Classical.choose_spec (T.translated q)).2

theorem hitOfCoset (a : S.L) (h : ∃ j, T.choice.J j ∧ a = S.B.add T.choice.a j) :
    T.Hit a :=
  (T.hitIff a).mpr h

end Datum
end LoopAssembly

namespace LoopAssembly
open SylowAlignment OnClasses HomogeneousClasses
universe g x a i
variable {G : Type g} {X : Type x} {A : Type a} {M : ZModule A}
variable {mx : G → X → X} {act : G → ZLinearMap M M}
variable {I : Type i} [DecidableEq I]

/-- One positive-degree global correction reaches all prescribed local
components by actual labeled arrows. The endpoint is not an equality
between the restricted coordinates and any chosen representatives. -/
theorem simultaneous (F : I → ProductAssembly.Factor mx act) (xs : List I)
    (hn : xs.Nodup) (hne : xs ≠ []) (hall : ∀ j, j ∈ xs)
    (hp : ∀ i j, i ≠ j → Nat.Coprime (F i).orbit.length (F j).orbit.length)
    (hd : ∀ i, (F i).data.finite.elements.length =
      ((xs.erase i).map (fun j => (F j).orbit.length)).prod)
    (m : Nat) (hm : 1 ≤ m)
    (T : (i : I) → Datum (ProductAssembly.slot m (F i))) :
    ∃ z : Cohomology mx act m, ∀ i, (T i).Hit ((ProductAssembly.slot m (F i)).take.toFun z) := by
  let D := fun i => ProductAssembly.slot m (F i)
  let β := ProductAssembly.weights F xs
  let C : (i : I) → Joint.Choice (D i) := fun i => (T i).choice
  refine ⟨Joint.assemble D xs β (Joint.averaged D β hm C), ?_⟩
  intro i
  exact (T i).hitOfCoset _ ((ProductAssembly.simultaneous F xs hn hne hall hp hd m hm).2.2 C i)

end LoopAssembly

#print axioms LoopAssembly.Paths.Related
#print axioms LoopAssembly.Paths.Loop
#print axioms LoopAssembly.Datum.Hit
#print axioms LoopAssembly.Paths.relatedRefl
#print axioms LoopAssembly.Paths.relatedSymm
#print axioms LoopAssembly.Paths.relatedTrans
#print axioms LoopAssembly.Paths.loopZero
#print axioms LoopAssembly.Paths.loopAdd
#print axioms LoopAssembly.Paths.loopNeg
#print axioms LoopAssembly.Paths.loopNat
#print axioms LoopAssembly.Paths.loopScale
#print axioms LoopAssembly.Paths.relatedIff
#print axioms LoopAssembly.Paths.zeroIff
#print axioms LoopAssembly.Paths.transport
#print axioms LoopAssembly.Paths.componentIff
#print axioms LoopAssembly.smallInverse
#print axioms LoopAssembly.Datum.hitExists
#print axioms LoopAssembly.Datum.hitTranslate
#print axioms LoopAssembly.Datum.loopTranslate
#print axioms LoopAssembly.Datum.loopStable
#print axioms LoopAssembly.Datum.componentStable
#print axioms LoopAssembly.Datum.rep
#print axioms LoopAssembly.Datum.repHit
#print axioms LoopAssembly.Datum.hitIff
#print axioms LoopAssembly.Datum.translated
#print axioms LoopAssembly.Datum.choice
#print axioms LoopAssembly.Datum.hitOfCoset
#print axioms LoopAssembly.simultaneous

/-!
# Intrinsic path data for the component calculation

Start with two groupoids, a functor between them, a target basepoint
and its loop chart. An object over x is an actual arrow from the
basepoint to the image of x. We use every such arrow as a moving
reference, avoiding any need to choose deck-equivariant coordinates
over all lower objects. Morphisms here concern reachability only:
the construction does not compute higher homotopy of a fibre.
-/
namespace CommaAssembly
open SylowAlignment OnClasses HomogeneousClasses
universe l o e a v g x i

structure Groupoid where
  Obj : Type o
  Arr : Obj → Obj → Type e
  id : (x : Obj) → Arr x x
  comp : {x y z : Obj} → Arr x y → Arr y z → Arr x z
  inv : {x y : Obj} → Arr x y → Arr y x
  assoc : ∀ {x y z w} (f : Arr x y) (g : Arr y z) (h : Arr z w),
    comp (comp f g) h = comp f (comp g h)
  left : ∀ {x y} (f : Arr x y), comp (id x) f = f
  right : ∀ {x y} (f : Arr x y), comp f (id y) = f
  cancel : ∀ {x y} (f : Arr x y), comp f (inv f) = id x
  cancel' : ∀ {x y} (f : Arr x y), comp (inv f) f = id y

/-- An additive chart on loops only, not a label on lower arrows. -/
structure Model {L : Type l} (B : ZModule L) where
  C : Groupoid.{o,e}
  D : Groupoid.{o,e}
  root : D.Obj
  atObj : C.Obj → D.Obj
  map : {x y : C.Obj} → C.Arr x y → D.Arr (atObj x) (atObj y)
  mapId : ∀ x, map (C.id x) = D.id (atObj x)
  mapComp : ∀ {x y z} (f : C.Arr x y) (g : C.Arr y z),
    map (C.comp f g) = D.comp (map f) (map g)
  read : D.Arr root root → L
  write : L → D.Arr root root
  readWrite : ∀ a, read (write a) = a
  writeRead : ∀ f, write (read f) = f
  readId : read (D.id root) = B.zero
  readComp : ∀ f g, read (D.comp f g) = B.add (read f) (read g)

namespace Model
variable {L : Type l} {B : ZModule L} (M : Model B)

def Lift := (x : M.C.Obj) × M.D.Arr M.root (M.atObj x)

def Shift (x : M.Lift) (a : L) : M.Lift :=
  ⟨x.1, M.D.comp (M.write a) x.2⟩

def Reach (x y : M.Lift) : Prop :=
  ∃ f : M.C.Arr x.1 y.1, M.D.comp x.2 (M.map f) = y.2

def label (x y : M.Lift) (f : M.C.Arr x.1 y.1) : L :=
  M.read (M.D.comp (M.D.comp x.2 (M.map f)) (M.D.inv y.2))

theorem unitLabel (x : M.Lift) : M.label x x (M.C.id x.1) = B.zero := by
  unfold label
  rw [M.mapId, M.D.right, M.D.cancel, M.readId]

theorem compLabel (x y z : M.Lift) (f : M.C.Arr x.1 y.1) (g : M.C.Arr y.1 z.1) :
    M.label x z (M.C.comp f g) = B.add (M.label x y f) (M.label y z g) := by
  unfold label
  rw [M.mapComp, ← M.readComp, M.D.assoc _ (M.D.inv y.2),
    ← M.D.assoc (M.D.inv y.2), ← M.D.assoc (M.D.inv y.2), M.D.cancel',
    M.D.left]
  simp only [M.D.assoc]

theorem revLabel (x y : M.Lift) (f : M.C.Arr x.1 y.1) :
    M.label y x (M.C.inv f) = B.smul (-1) (M.label x y f) := by
  apply CocycleTransfer.eqOfAddNegZero
  rw [Prism.negNeg, ← M.compLabel, M.C.cancel', M.unitLabel]

def paths : LoopAssembly.Paths B where
  Obj := M.Lift
  Arr x y := M.C.Arr x.1 y.1
  unit x := M.C.id x.1
  comp f g := M.C.comp f g
  rev f := M.C.inv f
  label {x y} f := M.label x y f
  unitLabel := M.unitLabel
  compLabel := fun {x y z} => M.compLabel x y z
  revLabel := fun {x y} => M.revLabel x y

theorem shiftZero (x : M.Lift) : M.Shift x B.zero = x := by
  cases x
  unfold Shift
  rw [← M.readId, M.writeRead, M.D.left]

theorem translate (x y : M.Lift) (f : M.C.Arr x.1 y.1) (a b : L) :
    M.D.comp (M.D.comp (M.write a) x.2) (M.map f) = M.D.comp (M.write b) y.2 ↔
      b = B.add a (M.label x y f) := by
  unfold label
  constructor
  · intro h
    rw [← M.readWrite a, ← M.readComp, ← M.D.assoc,
      ← M.D.assoc, h, M.D.assoc, M.D.cancel, M.D.right, M.readWrite]
  · intro h
    rw [h, ← M.readWrite a, ← M.readComp, M.writeRead, M.writeRead,
      M.D.assoc (M.write a) _ y.2, M.D.assoc _ (M.D.inv y.2),
      M.D.cancel', M.D.right, M.D.assoc]

theorem related (x y : M.Lift) (a b : L) :
    M.paths.Related (x, a) (y, b) ↔ M.Reach (M.Shift x a) (M.Shift y b) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, (M.translate x y f a b).mpr hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨f, (M.translate x y f a b).mp hf⟩

/-- One transformation, with the two functoriality laws needed on
paths from the basepoint. No chart away from the basepoint is used. -/
structure Change (F : ZLinearMap B B) where
  obj : M.C.Obj → M.C.Obj
  arr : {x y : M.C.Obj} → M.C.Arr x y → M.C.Arr (obj x) (obj y)
  path : (x : M.C.Obj) → M.D.Arr M.root (M.atObj x) → M.D.Arr M.root (M.atObj (obj x))
  post : ∀ {x y} (t : M.D.Arr M.root (M.atObj x)) (f : M.C.Arr x y),
    path y (M.D.comp t (M.map f)) = M.D.comp (path x t) (M.map (arr f))
  pre : ∀ x (t : M.D.Arr M.root (M.atObj x)) a,
    path x (M.D.comp (M.write a) t) = M.D.comp (M.write (F.toFun a)) (path x t)

namespace Change
variable {M} {F : ZLinearMap B B} (d : M.Change F)

def send (x : M.Lift) : M.Lift := ⟨d.obj x.1, d.path x.1 x.2⟩

theorem transport (x y : M.Lift) (h : M.Reach x y) : M.Reach (d.send x) (d.send y) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨d.arr f, ?_⟩
  exact (d.post x.2 f).symm.trans (congrArg (d.path y.1) hf)

theorem sendShift (x : M.Lift) (a : L) :
    d.send (M.Shift x a) = M.Shift (d.send x) (F.toFun a) := by
  unfold Shift send
  exact congrArg (fun t => (⟨d.obj x.1, t⟩ : M.Lift)) (d.pre x.1 x.2 a)

theorem preserves (x y : M.Lift) (a b : L) (h : M.paths.Related (x, a) (y, b)) :
    M.paths.Related (d.send x, F.toFun a) (d.send y, F.toFun b) := by
  apply (M.related _ _ _ _).mpr
  rw [← d.sendShift, ← d.sendShift]
  exact d.transport _ _ ((M.related _ _ _ _).mp h)

end Change
end Model

variable {A : Type a} {V : Type v} {M : ZModule A} {G : ZModule V} {m : Nat}

/-- The target lift need only be invariant up to an intrinsic arrow. -/
structure Input (S : Joint.Slot M G m) where
  data : Model.{_,o,e} S.B
  origin : data.Lift
  target : data.Lift
  lower : Nonempty (data.C.Arr target.1 origin.1)
  deck : (q : S.Q) → data.Change (qAction S.data.small m q)
  fixed : ∀ q, (deck q).send origin = origin
  invariant : ∀ q, data.Reach target ((deck q).send target)

namespace Input
variable {S : Joint.Slot M G m} (T : Input S)

def datum : LoopAssembly.Datum S where
  paths := T.data.paths
  origin := T.origin
  target := (T.target, S.B.zero)
  lower := T.lower
  deck q z := ((T.deck q).send z.1, (qAction S.data.small m q).toFun z.2)
  preserves q x y h := (T.deck q).preserves x.1 y.1 x.2 y.2 h
  linear q a := by
    change ((T.deck q).send T.origin, (qAction S.data.small m q).toFun a) = _
    rw [T.fixed]
    rfl
  invariant q := by
    apply (T.data.related _ _ _ _).mpr
    rw [(qAction S.data.small m q).mapZero, T.data.shiftZero, T.data.shiftZero]
    exact T.invariant q

theorem hit (a : S.L) :
    T.datum.Hit a ↔ T.data.Reach T.target (T.data.Shift T.origin a) := by
  change T.data.paths.Related (T.target, S.B.zero) (T.origin, a) ↔ _
  rw [T.data.related, T.data.shiftZero]

/-- Recover the intrinsic lift represented by chart data. -/
def evaluate (w : T.datum.paths.Obj × S.L) : T.data.Lift := T.data.Shift w.1 w.2

theorem onArrow (v w : T.datum.paths.Obj × S.L) (h : T.datum.paths.Related v w) :
    T.data.Reach (T.evaluate v) (T.evaluate w) :=
  (T.data.related v.1 w.1 v.2 w.2).mp h

theorem onTarget : T.evaluate T.datum.target = T.target :=
  T.data.shiftZero T.target

theorem onOrigin (a : S.L) : T.evaluate (T.datum.origin, a) = T.data.Shift T.origin a := rfl

end Input
end CommaAssembly

namespace CommaAssembly
open SylowAlignment OnClasses HomogeneousClasses
universe g x a i
variable {G : Type g} {X : Type x} {A : Type a} {M : ZModule A}
variable {mx : G → X → X} {act : G → ZLinearMap M M}
variable {I : Type i} [DecidableEq I]

/-- One common class, with actual lower arrows implementing the required
identifications of target paths. -/
theorem simultaneous (F : I → ProductAssembly.Factor mx act) (xs : List I)
    (hn : xs.Nodup) (hne : xs ≠ []) (hall : ∀ j, j ∈ xs)
    (hp : ∀ i j, i ≠ j → Nat.Coprime (F i).orbit.length (F j).orbit.length)
    (hd : ∀ i, (F i).data.finite.elements.length =
      ((xs.erase i).map (fun j => (F j).orbit.length)).prod)
    (m : Nat) (hm : 1 ≤ m)
    (T : (i : I) → Input (ProductAssembly.slot m (F i))) :
    ∃ z : Cohomology mx act m, ∀ i, (T i).data.Reach (T i).target
      ((T i).data.Shift (T i).origin ((ProductAssembly.slot m (F i)).take.toFun z)) := by
  obtain ⟨z, hz⟩ := LoopAssembly.simultaneous F xs hn hne hall hp hd m hm (fun i => (T i).datum)
  exact ⟨z, fun i => ((T i).hit _).mp (hz i)⟩

end CommaAssembly

#print axioms CommaAssembly.Model.Lift
#print axioms CommaAssembly.Model.Shift
#print axioms CommaAssembly.Model.Reach
#print axioms CommaAssembly.Model.label
#print axioms CommaAssembly.Model.unitLabel
#print axioms CommaAssembly.Model.compLabel
#print axioms CommaAssembly.Model.revLabel
#print axioms CommaAssembly.Model.paths
#print axioms CommaAssembly.Model.shiftZero
#print axioms CommaAssembly.Model.translate
#print axioms CommaAssembly.Model.related
#print axioms CommaAssembly.Model.Change.send
#print axioms CommaAssembly.Model.Change.transport
#print axioms CommaAssembly.Model.Change.sendShift
#print axioms CommaAssembly.Model.Change.preserves
#print axioms CommaAssembly.Input.datum
#print axioms CommaAssembly.Input.hit
#print axioms CommaAssembly.Input.evaluate
#print axioms CommaAssembly.Input.onArrow
#print axioms CommaAssembly.Input.onTarget
#print axioms CommaAssembly.Input.onOrigin
#print axioms CommaAssembly.simultaneous

/-!
# Compatible towers from obstruction and path data

Tower index t refers to the section at level t+1. Passing to the next
level uses cohomology in degree t+3 for the obstruction and t+2 for
translations. Global objects here are sections, not components. The
local observations are components. Geometric interpretation of the
input laws and passage from a sequence to an actual section of the
original space are outside this argument.
-/

namespace TowerAssembly
open SylowAlignment HomogeneousClasses ProductAssembly

universe i s c a g x p q y o e

/-- Local targets form a family of compatible components. -/
structure Tower (I : Type i) where
  Sec : Nat → Type s
  Comp : Nat → I → Type c
  project : (t : Nat) → Sec (t+1) → Sec t
  forget : (t : Nat) → (j : I) → Comp (t+1) j → Comp t j
  observe : (t : Nat) → Sec t → (j : I) → Comp t j
  target : (t : Nat) → (j : I) → Comp t j
  compatible : ∀ t j, forget t j (target (t+1) j) = target t j

variable {I : Type i} {B : Tower I} {t : Nat}

def Tower.Aligned (B : Tower I) (t : Nat) (b : B.Sec t) : Prop :=
  ∀ j, B.observe t b j = B.target t j

variable [DecidableEq I]

/-- One geometric input package per stage. There is no assumption of
a global unobstructed lift for every lower section. Once unobstructed,
the available translations of a lift are represented by actual upper
sections. Their local observations agree with shifting the origin path
by the restricted translation class. An intrinsic arrow between two
such path objects preserves the observed upper component. -/
structure Layer (B : Tower I) (t : Nat) where
  G : Type g
  X : Type x
  A : Type a
  M : ZModule A
  move : G → X → X
  act : G → ZLinearMap M M
  F : I → ProductAssembly.Factor.{g,x,a,p,q,y} move act
  xs : List I
  hn : xs.Nodup
  hne : xs ≠ []
  hall : ∀ j, j ∈ xs
  hp : ∀ j k, j ≠ k → Nat.Coprime (F j).orbit.length (F k).orbit.length
  hd : ∀ j, (F j).data.finite.elements.length =
    ((xs.erase j).map (fun k => (F k).orbit.length)).prod
  obstruction : B.Sec t → Cohomology move act (t+3)
  localObstruction : (j : I) → B.Comp t j → (slot (t+3) (F j)).L
  natural : ∀ b j, (slot (t+3) (F j)).take.toFun (obstruction b) =
    localObstruction j (B.observe t b j)
  vanishesOnLifts : ∀ j v, localObstruction j (B.forget t j v) =
    (slot (t+3) (F j)).B.zero
  translate : (b : B.Sec t) → obstruction b = (cohomologyModule move act (t+3)).zero →
    Cohomology move act (t+2) → B.Sec (t+1)
  over : ∀ b h z, B.project t (translate b h z) = b
  chart : (b : B.Sec t) → B.Aligned t b →
    obstruction b = (cohomologyModule move act (t+3)).zero →
    (j : I) → CommaAssembly.Input.{o,e,_,_,_,_,_} (slot (t+2) (F j))
  read : (b : B.Sec t) → (hb : B.Aligned t b) →
    (h : obstruction b = (cohomologyModule move act (t+3)).zero) →
    (j : I) → (chart b hb h j).data.Lift → B.Comp (t+1) j
  onArrow : ∀ b hb h j v w, (chart b hb h j).data.Reach v w →
    read b hb h j v = read b hb h j w
  onTarget : ∀ b hb h j, read b hb h j (chart b hb h j).target = B.target (t+1) j
  onTranslation : ∀ b hb h j z, B.observe (t+1) (translate b h z) j =
    read b hb h j ((chart b hb h j).data.Shift (chart b hb h j).origin
      ((slot (t+2) (F j)).take.toFun z))

namespace Layer
variable (D : Layer B t)

theorem restrictedZero (b : B.Sec t) (hb : B.Aligned t b) (j : I) :
    (slot (t+3) (D.F j)).take.toFun (D.obstruction b) =
      (slot (t+3) (D.F j)).B.zero := by
  rw [D.natural, hb j, ← B.compatible t j]
  exact D.vanishesOnLifts j (B.target (t+1) j)

theorem unobstructed (b : B.Sec t) (hb : B.Aligned t b) :
    D.obstruction b = (cohomologyModule D.move D.act (t+3)).zero := by
  refine Joint.detect (fun j => slot (t+3) (D.F j)) D.xs (Nat.succ_pos _)
    (weights D.F D.xs) (weightSum D.F D.xs D.hn D.hne D.hp D.hd (t+3)) _ _ ?_
  intro j
  exact (D.restrictedZero b hb j).trans (slot (t+3) (D.F j)).take.mapZero.symm

include D in
/-- One common translation works at every local index. The target need
not be connected to the unshifted origin path. -/
theorem advance (b : B.Sec t) (hb : B.Aligned t b) :
    ∃ v : B.Sec (t+1), B.project t v = b ∧ B.Aligned (t+1) v := by
  have h := D.unobstructed b hb
  obtain ⟨z, hz⟩ := CommaAssembly.simultaneous D.F D.xs D.hn D.hne D.hall D.hp D.hd
    (t+2) (Nat.succ_pos _) (D.chart b hb h)
  refine ⟨D.translate b h z, D.over b h z, ?_⟩
  intro j
  exact (D.onTranslation b hb h j z).trans
    ((D.onArrow b hb h j _ _ (hz j)).symm.trans (D.onTarget b hb h j))

end Layer

/-- The choice is made along one recursive chain, not separately at
each depth. The projection equalities are equalities of sections. -/
theorem compatibleSections (D : (n : Nat) → Layer B n)
    (start : B.Sec 0) (hstart : B.Aligned 0 start) :
    ∃ f : (n : Nat) → B.Sec n, f 0 = start ∧
      (∀ n, B.project n (f (n+1)) = f n) ∧
      (∀ n j, B.observe n (f n) j = B.target n j) := by
  let Good := fun n => {b : B.Sec n // B.Aligned n b}
  let next : (n : Nat) → Good n → Good (n+1) := fun n b =>
    ⟨Classical.choose ((D n).advance b.val b.property),
      (Classical.choose_spec ((D n).advance b.val b.property)).2⟩
  let chain : (n : Nat) → Good n := Nat.rec (motive := Good) ⟨start,hstart⟩ next
  refine ⟨fun n => (chain n).val, rfl, ?_, fun n => (chain n).property⟩
  intro n
  exact (Classical.choose_spec ((D n).advance (chain n).val (chain n).property)).1

end TowerAssembly

#print axioms TowerAssembly.Tower.Aligned
#print axioms TowerAssembly.Layer.restrictedZero
#print axioms TowerAssembly.Layer.unobstructed
#print axioms TowerAssembly.Layer.advance
#print axioms TowerAssembly.compatibleSections
