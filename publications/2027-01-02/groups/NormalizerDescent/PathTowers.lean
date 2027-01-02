import Std

/-!
C325. Finite averaging with torsion coefficients.

The list may, in particular, enumerate a finite group once. Only permutation
under left translation is used. Scalars are integers; the displayed Bezout
relation is data, not a division operation on the coefficient group.
-/

namespace Affine

universe u v w

variable {Q : Type u} {A : Type v} {E : Type w}
variable [Mul Q] [Zero A] [Add A] [Neg A] [SMul Int A]

structure System (Q : Type u) (A : Type v) [Mul Q] [Zero A] [Add A] [Neg A]
    [SMul Int A] where
  mulAssoc : ∀ g h k : Q, g * h * k = g * (h * k)
  elts : List Q
  perm : ∀ g : Q, (elts.map (fun h => g * h)).Perm elts
  assoc : ∀ x y z : A, (x + y) + z = x + (y + z)
  comm : ∀ x y : A, x + y = y + x
  addZero : ∀ x : A, x + 0 = x
  addNeg : ∀ x : A, x + (-x) = 0
  addScale : ∀ (a b : Int) (x : A), (a + b) • x = (a • x) + (b • x)
  mulScale : ∀ (a b : Int) (x : A), (a * b) • x = a • (b • x)
  scaleAdd : ∀ (a : Int) (x y : A), a • (x + y) = (a • x) + (a • y)
  oneScale : ∀ x : A, (1 : Int) • x = x
  zeroScale : ∀ x : A, (0 : Int) • x = 0
  scaleZero : ∀ a : Int, a • (0 : A) = 0
  act : Q → A → A
  actMul : ∀ (g h : Q) (x : A), act (g * h) x = act g (act h x)
  actZero : ∀ g : Q, act g 0 = 0
  actAdd : ∀ (g : Q) (x y : A), act g (x + y) = act g x + act g y
  actScale : ∀ (g : Q) (a : Int) (x : A), act g (a • x) = a • act g x
  m : Int
  kill : ∀ x : A, m • x = 0
  r : Int
  t : Int
  bezout : r * (elts.length : Int) + t * m = 1

variable (S : System Q A)

include S in
theorem zeroAdd (x : A) : 0 + x = x := by
  rw [S.comm, S.addZero]

include S in
theorem negAdd (x : A) : (-x) + x = 0 := by
  rw [S.comm, S.addNeg]

include S in
theorem eqNeg (x y : A) (h : x + y = 0) : x = -y := by
  calc
    x = x + (y + (-y)) := by rw [S.addNeg, S.addZero]
    _ = -y := by rw [← S.assoc, h, zeroAdd S]

include S in
theorem interchange (x y z w : A) :
    (x + y) + (z + w) = (x + z) + (y + w) := by
  rw [S.assoc x y, ← S.assoc y z, S.comm y z, S.assoc z y, ← S.assoc x z]

def total (f : Q → A) : List Q → A
  | [] => 0
  | x :: xs => f x + total f xs

include S in
theorem totalPerm (f : Q → A) {l l' : List Q} (p : l.Perm l') :
    total f l = total f l' := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [total, total, ih]
  | swap x y l =>
      simp only [total]
      rw [← S.assoc, S.comm (f y) (f x), S.assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Mul Q] [Neg A] [SMul Int A] in
theorem totalMap (f : Q → A) (p : Q → Q) (l : List Q) :
    total (fun x => f (p x)) l = total f (l.map p) := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, total, total, ih]

omit [Mul Q] [Neg A] [SMul Int A] in
theorem totalCongr {f k : Q → A} (h : ∀ g, f g = k g) (l : List Q) :
    total f l = total k l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [total, total, ih, h x]

include S in
theorem totalConst (x : A) (l : List Q) :
    total (fun _ => x) l = (l.length : Int) • x := by
  induction l with
  | nil => exact (S.zeroScale x).symm
  | cons h l ih =>
      rw [total, ih, List.length_cons, Int.natCast_succ, S.addScale, S.oneScale, S.comm]

include S in
theorem totalAdd (f k : Q → A) (l : List Q) :
    total (fun x => f x + k x) l = total f l + total k l := by
  induction l with
  | nil => exact (S.addZero 0).symm
  | cons x l ih =>
      simp only [total, ih]
      exact interchange S _ _ _ _

theorem totalAct (g : Q) (f : Q → A) (l : List Q) :
    total (fun x => S.act g (f x)) l = S.act g (total f l) := by
  induction l with
  | nil => exact (S.actZero g).symm
  | cons x l ih => rw [total, total, ih, S.actAdd]

def mean (f : Q → A) : A := S.r • total f S.elts

theorem meanCongr {f k : Q → A} (h : ∀ g, f g = k g) : mean S f = mean S k := by
  unfold mean
  rw [totalCongr h]

theorem meanConst (x : A) : mean S (fun _ => x) = x := by
  calc
    mean S (fun _ => x) = (S.r * (S.elts.length : Int)) • x := by
      rw [mean, totalConst S, S.mulScale]
    _ = (S.r * (S.elts.length : Int) + S.t * S.m) • x := by
      rw [S.addScale, S.mulScale S.t, S.kill, S.scaleZero, S.addZero]
    _ = x := by rw [S.bezout, S.oneScale]

theorem meanAdd (f k : Q → A) :
    mean S (fun x => f x + k x) = mean S f + mean S k := by
  unfold mean
  rw [totalAdd S, S.scaleAdd]

theorem meanAct (g : Q) (f : Q → A) :
    mean S (fun x => S.act g (f x)) = S.act g (mean S f) := by
  unfold mean
  rw [totalAct, S.actScale]

theorem meanTranslate (g : Q) (f : Q → A) :
    mean S (fun x => f (g * x)) = mean S f := by
  unfold mean
  rw [totalMap f (fun x => g * x), totalPerm S f (S.perm g)]

/-- The affine maps x ↦ b(g) + g·x share the explicit fixed point mean(b). -/
theorem affineFixed (b : Q → A)
    (hb : ∀ g h, b (g * h) = b g + S.act g (b h)) (g : Q) :
    b g + S.act g (mean S b) = mean S b := by
  calc
    _ = mean S (fun h => b g + S.act g (b h)) := by
      rw [meanAdd S (fun _ => b g) (fun h => S.act g (b h)), meanConst, meanAct]
    _ = mean S (fun h => b (g * h)) := meanCongr S (fun h => (hb g h).symm)
    _ = _ := meanTranslate S g b

theorem oneCoboundary (b : Q → A)
    (hb : ∀ g h, b (g * h) = b g + S.act g (b h)) (g : Q) :
    b g = mean S b + (-(S.act g (mean S b))) := by
  calc
    b g = (b g + S.act g (mean S b)) + (-(S.act g (mean S b))) := by
      rw [S.assoc, S.addNeg, S.addZero]
    _ = _ := by rw [affineFixed S b hb g]

/-- Inhomogeneous 2-cocycle, not required to be normalized. -/
def Cocycle (c : Q → Q → A) : Prop :=
  ∀ g h k, c g h + c (g * h) k = S.act g (c h k) + c g (h * k)

/-- B(g) is the average of c(g,k) over its last variable k. -/
def primitive (c : Q → Q → A) (g : Q) : A := mean S (c g)

theorem twoCoboundary (c : Q → Q → A) (hc : Cocycle S c) (g h : Q) :
    primitive S c g + S.act g (primitive S c h) = c g h + primitive S c (g * h) := by
  unfold primitive
  calc
    _ = mean S (fun k => S.act g (c h k) + c g (h * k)) := by
      rw [meanAdd S (fun k => S.act g (c h k)) (fun k => c g (h * k)),
        meanAct, meanTranslate, S.comm]
    _ = mean S (fun k => c g h + c (g * h) k) :=
      meanCongr S (fun k => (hc g h k).symm)
    _ = _ := by rw [meanAdd S (fun _ => c g h) (c (g * h)), meanConst]

/-- Coordinates for a chosen system of lifts. The defect need not vanish. -/
structure Extension (S : System Q A) (E : Type w) [Mul E] where
  project : E → Q
  lift : Q → A → E
  defect : Q → Q → A
  projectLift : ∀ (g : Q) (x : A), project (lift g x) = g
  faithful : ∀ (g : Q) (x y : A), lift g x = lift g y → x = y
  assoc : ∀ x y z : E, x * y * z = x * (y * z)
  mulLift : ∀ (g h : Q) (x y : A), lift g x * lift h y =
    lift (g * h) ((x + S.act g y) + defect g h)

variable [Mul E] (X : Extension S E)

theorem defectCocycle : Cocycle S X.defect := by
  intro g h k
  have a := X.assoc (X.lift g 0) (X.lift h 0) (X.lift k 0)
  simp only [X.mulLift, S.actZero, zeroAdd S, S.addZero, S.mulAssoc] at a
  exact X.faithful _ _ _ a

def splitting (g : Q) : E := X.lift g (-(primitive S X.defect g))

theorem splittingProjects (g : Q) : X.project (splitting S X g) = g :=
  X.projectLift g _

theorem splittingMul (g h : Q) : splitting S X g * splitting S X h = splitting S X (g * h) := by
  unfold splitting
  rw [X.mulLift]
  apply congrArg (X.lift (g * h))
  apply eqNeg S
  rw [S.assoc, ← twoCoboundary S X.defect (defectCocycle S X) g h,
    interchange S, negAdd S, ← S.actAdd, negAdd S, S.actZero, S.addZero]

theorem existsSplitting :
    ∃ s : Q → E, (∀ g, X.project (s g) = g) ∧ (∀ g h, s g * s h = s (g * h)) :=
  ⟨splitting S X, splittingProjects S X, splittingMul S X⟩


/-! Recover the coordinate law from a set-theoretic section, an identification
of the kernel with A, and the specified conjugation action. No defect or
multiplicativity of the original section is assumed. -/

variable [One Q] [Inv Q] [One E] [Inv E]

structure KernelData (S : System Q A) (E : Type w) [Mul E] [One E] [Inv E] where
  assoc : ∀ x y z : E, x * y * z = x * (y * z)
  unitR : ∀ x : E, x * 1 = x
  invL : ∀ x : E, x⁻¹ * x = 1
  invR : ∀ x : E, x * x⁻¹ = 1
  unitLQ : ∀ g : Q, 1 * g = g
  invRQ : ∀ g : Q, g * g⁻¹ = 1
  project : E → Q
  projectMul : ∀ x y : E, project (x * y) = project x * project y
  projectInv : ∀ x : E, project x⁻¹ = (project x)⁻¹
  rep : Q → E
  repProj : ∀ g, project (rep g) = g
  embed : A → E
  embedAdd : ∀ x y, embed (x + y) = embed x * embed y
  embedInj : ∀ x y, embed x = embed y → x = y
  embedProj : ∀ x, project (embed x) = 1
  extract : E → A
  onKernel : ∀ e, project e = 1 → embed (extract e) = e
  conjugation : ∀ g y, rep g * embed y = embed (S.act g y) * rep g

variable (K : KernelData S E)

def factor (g h : Q) : A :=
  K.extract (K.rep g * K.rep h * (K.rep (g * h))⁻¹)

theorem factorLaw (g h : Q) :
    K.rep g * K.rep h = K.embed (factor S K g h) * K.rep (g * h) := by
  have hker : K.project (K.rep g * K.rep h * (K.rep (g * h))⁻¹) = 1 := by
    rw [K.projectMul, K.projectInv, K.projectMul, K.repProj, K.repProj, K.repProj, K.invRQ]
  rw [factor, K.onKernel _ hker, K.assoc, K.invL, K.unitR]

def coordinates : Extension S E where
  project := K.project
  lift g x := K.embed x * K.rep g
  defect := factor S K
  projectLift g x := by rw [K.projectMul, K.embedProj, K.unitLQ, K.repProj]
  faithful g x y h := by
    have hh := congrArg (fun e => e * (K.rep g)⁻¹) h
    change (K.embed x * K.rep g) * (K.rep g)⁻¹ =
      (K.embed y * K.rep g) * (K.rep g)⁻¹ at hh
    rw [K.assoc, K.assoc, K.invR, K.unitR, K.unitR] at hh
    exact K.embedInj _ _ hh
  assoc := K.assoc
  mulLift g h x y := by
    rw [K.assoc, ← K.assoc (K.rep g), K.conjugation, K.assoc _ (K.rep g),
      factorLaw S K, K.embedAdd, K.embedAdd, K.assoc, K.assoc]

theorem kernelSplitting :
    ∃ s : Q → E, (∀ g, K.project (s g) = g) ∧ (∀ g h, s g * s h = s (g * h)) :=
  existsSplitting S (coordinates S K)

end Affine
#print axioms Affine.zeroAdd
#print axioms Affine.negAdd
#print axioms Affine.eqNeg
#print axioms Affine.interchange
#print axioms Affine.total
#print axioms Affine.totalPerm
#print axioms Affine.totalMap
#print axioms Affine.totalCongr
#print axioms Affine.totalConst
#print axioms Affine.totalAdd
#print axioms Affine.totalAct
#print axioms Affine.mean
#print axioms Affine.meanCongr
#print axioms Affine.meanConst
#print axioms Affine.meanAdd
#print axioms Affine.meanAct
#print axioms Affine.meanTranslate
#print axioms Affine.affineFixed
#print axioms Affine.oneCoboundary
#print axioms Affine.Cocycle
#print axioms Affine.primitive
#print axioms Affine.twoCoboundary
#print axioms Affine.defectCocycle
#print axioms Affine.splitting
#print axioms Affine.splittingProjects
#print axioms Affine.splittingMul
#print axioms Affine.existsSplitting
#print axioms Affine.factor
#print axioms Affine.factorLaw
#print axioms Affine.coordinates
#print axioms Affine.kernelSplitting

/-!
Extendable images in countable towers.

Everything here is algebraic or set-theoretic.  In particular no unrestricted
transition map is postulated surjective.  The two one-stage averaging results
are explicit hypotheses (SplitStep and FixedStep), not hidden axioms.
The final representative-lifting criterion is separate from path geometry.
-/
namespace C325.Threads

/-- Select an infinite compatible sequence from a specified starting point. -/
theorem successive {X : Nat → Type} (r : ∀ n, X n → X (n+1) → Prop)
    (x : X 0) (next : ∀ n a, ∃ b, r n a b) :
    ∃ s : ∀ n, X n, s 0 = x ∧ ∀ n, r n (s n) (s (n+1)) := by
  let f : ∀ n, X n → X (n+1) := fun n a => Classical.choose (next n a)
  let s : ∀ n, X n := fun n => Nat.rec x f n
  exact ⟨s, rfl, fun n => Classical.choose_spec (next n (s n))⟩

structure Tower where
  X : Nat → Type
  down : ∀ n, X (n+1) → X n

def Tower.Thread (T : Tower) :=
  {s : ∀ n, T.X n // ∀ n, T.down n (s (n+1)) = s n}

def Tower.D (T : Tower) (n : Nat) (x : T.X n) : Prop :=
  ∃ t : T.Thread, t.val n = x

theorem Tower.restrict (T : Tower) (n : Nat) (x : T.X (n+1)) (hx : T.D (n+1) x) :
    T.D n (T.down n x) := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨t, (t.property n).symm⟩

theorem Tower.onto (T : Tower) (n : Nat) (x : T.X n) (hx : T.D n x) :
    ∃ y, T.D (n+1) y ∧ T.down n y = x := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨t.val (n+1), ⟨t, rfl⟩, t.property n⟩

structure Grp (X : Type) where
  one : X
  mul : X → X → X
  inv : X → X
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left : ∀ a, mul one a = a
  right : ∀ a, mul a one = a
  inverse : ∀ a, mul (inv a) a = one

variable {X Y Q : Type}

structure Morph (G : Grp X) (H : Grp Y) (f : X → Y) : Prop where
  one : f G.one = H.one
  mul : ∀ a b, f (G.mul a b) = H.mul (f a) (f b)
  inv : ∀ a, f (G.inv a) = H.inv (f a)

namespace Grp
variable (G : Grp X)

theorem cancelLeft (a : X) {b c : X} (h : G.mul a b = G.mul a c) : b = c := by
  have e := congrArg (G.mul (G.inv a)) h
  rw [← G.assoc, ← G.assoc, G.inverse, G.left, G.left] at e
  exact e

theorem rightInverse (a : X) : G.mul a (G.inv a) = G.one := by
  apply G.cancelLeft (G.inv a)
  rw [← G.assoc, G.inverse, G.left, G.right]

theorem cancelRight (a : X) {b c : X} (h : G.mul b a = G.mul c a) : b = c := by
  have e := congrArg (fun t => G.mul t (G.inv a)) h
  rw [G.assoc, G.assoc, G.rightInverse, G.right, G.right] at e
  exact e

theorem invOne : G.inv G.one = G.one := (G.right _).symm.trans (G.inverse _)

theorem invInv (a : X) : G.inv (G.inv a) = a :=
  G.cancelRight (G.inv a) ((G.inverse _).trans (G.rightInverse a).symm)

theorem invMul (a b : X) : G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply G.cancelRight (G.mul a b)
  rw [G.inverse, G.assoc, ← G.assoc (G.inv a), G.inverse, G.left, G.inverse]
end Grp

theorem Morph.of_mul {G : Grp X} {H : Grp Y} {f : X → Y}
    (h : ∀ a b, f (G.mul a b) = H.mul (f a) (f b)) : Morph G H f := by
  have e : f G.one = H.one := by
    apply H.cancelLeft (f G.one)
    rw [← h, G.left, H.right]
  refine ⟨e, h, fun a => ?_⟩
  apply H.cancelRight (f a)
  rw [← h, G.inverse, e, H.inverse]

structure Sub (G : Grp X) (S : X → Prop) : Prop where
  one : S G.one
  mul : ∀ a b, S a → S b → S (G.mul a b)
  inv : ∀ a, S a → S (G.inv a)

def Grp.pow (G : Grp X) (a : X) (m : Nat) : X := Nat.rec G.one (fun _ b => G.mul a b) m

structure BoundedAb (G : Grp X) (m : Nat) (S : X → Prop) : Prop where
  comm : ∀ a b, S a → S b → G.mul a b = G.mul b a
  killed : ∀ a, S a → G.pow a m = G.one

theorem BoundedAb.shrink {G : Grp X} {m : Nat} {S R : X → Prop}
    (h : BoundedAb G m S) (inc : ∀ a, R a → S a) : BoundedAb G m R :=
  ⟨fun a b ha hb => h.comm a b (inc a ha) (inc b hb),
   fun a ha => h.killed a (inc a ha)⟩

structure GroupTower extends Tower where
  g : ∀ n, Grp (X n)
  map : ∀ n, Morph (g (n+1)) (g n) (down n)

namespace GroupTower
variable (T : GroupTower)

theorem imageSub (n : Nat) : Sub (T.g n) (T.D n) := by
  constructor
  · exact ⟨⟨fun i => (T.g i).one, fun i => (T.map i).one⟩, rfl⟩
  · rintro a b ⟨s, rfl⟩ ⟨t, rfl⟩
    refine ⟨⟨fun i => (T.g i).mul (s.val i) (t.val i), ?_⟩, rfl⟩
    intro i
    rw [(T.map i).mul, s.property i, t.property i]
  · rintro a ⟨s, rfl⟩
    refine ⟨⟨fun i => (T.g i).inv (s.val i), ?_⟩, rfl⟩
    intro i
    rw [(T.map i).inv, s.property i]

def K (n : Nat) (a : T.X (n+1)) : Prop := T.down n a = (T.g n).one

def L (n : Nat) (a : T.X (n+1)) : Prop := T.D (n+1) a ∧ T.K n a

theorem kernelSub (n : Nat) : Sub (T.g (n+1)) (T.L n) := by
  constructor
  · exact ⟨(T.imageSub _).one, (T.map n).one⟩
  · rintro a b ⟨ha, h⟩ ⟨hb, k⟩
    refine ⟨(T.imageSub _).mul a b ha hb, ?_⟩
    unfold K at *
    rw [(T.map n).mul, h, k, (T.g n).left]
  · rintro a ⟨ha, h⟩
    refine ⟨(T.imageSub _).inv a ha, ?_⟩
    unfold K at *
    rw [(T.map n).inv, h]
    exact ((T.g n).right _).symm.trans ((T.g n).inverse _)

theorem kernelBound {m : Nat} (n : Nat) (h : BoundedAb (T.g (n+1)) m (T.K n)) :
    BoundedAb (T.g (n+1)) m (T.L n) :=
  h.shrink fun _ ha => ha.2
end GroupTower

/-- The first quotient is injective (the tower starts at the trivial kernel). -/
structure Extensions (T : GroupTower) (B : Grp Q) where
  π : ∀ n, T.X n → Q
  hom : ∀ n, Morph (T.g n) B (π n)
  over : ∀ n x, π n (T.down n x) = π (n+1) x
  initial : Function.Injective (π 0)

namespace Extensions
variable {T : GroupTower} {B : Grp Q} (A : Extensions T B)

/-- A thread lifting each prescribed quotient element, not yet a homomorphism. -/
def Liftable : Prop := ∀ q, ∃ t : T.Thread, ∀ n, A.π n (t.val n) = q

theorem ontoQuotient (h : A.Liftable) (n : Nat) (q : Q) :
    ∃ x, T.D n x ∧ A.π n x = q := by
  obtain ⟨t, ht⟩ := h q
  exact ⟨t.val n, ⟨t, rfl⟩, ht n⟩

structure Section (n : Nat) (s : Q → T.X n) : Prop where
  hom : Morph B (T.g n) s
  sec : ∀ q, A.π n (s q) = q
  ext : ∀ q, T.D n (s q)

/-- H² input: any qualifying subgroup over Q admits a homomorphic section.
The caller supplies this for its own finite coprime setting. -/
def SplitStep (m : Nat) : Prop :=
  ∀ (n : Nat) (S : T.X (n+1) → Prop), Sub (T.g (n+1)) S →
    (∀ q, ∃ a, S a ∧ A.π (n+1) a = q) →
    BoundedAb (T.g (n+1)) m (fun a => S a ∧ A.π (n+1) a = B.one) →
    ∃ s, Morph B (T.g (n+1)) s ∧ ∀ q, S (s q) ∧ A.π (n+1) (s q) = q

theorem start (h : A.Liftable) : ∃ s, A.Section 0 s := by
  let s := fun q => Classical.choose (A.ontoQuotient h 0 q)
  have sec : ∀ q, A.π 0 (s q) = q := fun q => (Classical.choose_spec (A.ontoQuotient h 0 q)).2
  refine ⟨s, ⟨?_, sec, fun q => (Classical.choose_spec (A.ontoQuotient h 0 q)).1⟩⟩
  constructor
  · exact A.initial ((sec _).trans (A.hom 0).one.symm)
  · intro a b
    apply A.initial
    rw [sec, (A.hom 0).mul, sec, sec]
  · intro a
    apply A.initial
    rw [sec, (A.hom 0).inv, sec]

/-- Pullback of the previous section inside the extendable image. -/
def pull (n : Nat) (s : Q → T.X n) (a : T.X (n+1)) : Prop :=
  T.D (n+1) a ∧ T.down n a = s (A.π (n+1) a)

theorem pullSub (n : Nat) {s : Q → T.X n} (hs : A.Section n s) :
    Sub (T.g (n+1)) (A.pull n s) := by
  constructor
  · refine ⟨(T.imageSub _).one, ?_⟩
    rw [(T.map n).one, (A.hom _).one, hs.hom.one]
  · rintro a b ⟨ha, h⟩ ⟨hb, k⟩
    refine ⟨(T.imageSub _).mul a b ha hb, ?_⟩
    rw [(T.map n).mul, h, k, (A.hom _).mul, hs.hom.mul]
  · rintro a ⟨ha, h⟩
    refine ⟨(T.imageSub _).inv a ha, ?_⟩
    rw [(T.map n).inv, h, (A.hom _).inv, hs.hom.inv]

theorem lift {m : Nat} (step : A.SplitStep m) (n : Nat)
    (bound : BoundedAb (T.g (n+1)) m (T.K n)) {s : Q → T.X n} (hs : A.Section n s) :
    ∃ t, A.Section (n+1) t ∧ ∀ q, T.down n (t q) = s q := by
  have onto : ∀ q, ∃ a, A.pull n s a ∧ A.π (n+1) a = q := by
    intro q
    obtain ⟨a, ha, he⟩ := T.onto n _ (hs.ext q)
    have p : A.π (n+1) a = q := by rw [← A.over, he, hs.sec]
    exact ⟨a, ⟨ha, by rw [p, he]⟩, p⟩
  have ker : ∀ a, (A.pull n s a ∧ A.π (n+1) a = B.one) → T.L n a := by
    rintro a ⟨⟨ha, hd⟩, hp⟩
    exact ⟨ha, hd.trans (by rw [hp, hs.hom.one])⟩
  obtain ⟨t, hm, ht⟩ := step n _ (A.pullSub n hs) onto ((T.kernelBound n bound).shrink ker)
  refine ⟨t, ⟨hm, fun q => (ht q).2, fun q => (ht q).1.1⟩, fun q => ?_⟩
  exact (ht q).1.2.trans (congrArg s (ht q).2)

theorem compatible {m : Nat} (h : A.Liftable) (step : A.SplitStep m)
    (bounds : ∀ n, BoundedAb (T.g (n+1)) m (T.K n)) :
    ∃ s : ∀ n, Q → T.X n, (∀ n, A.Section n (s n)) ∧
      ∀ n q, T.down n (s (n+1) q) = s n q := by
  obtain ⟨s, hs⟩ := A.start h
  let S := fun n => {f // A.Section n f}
  let r : ∀ n, S n → S (n+1) → Prop :=
    fun n f g => ∀ q, T.down n (g.val q) = f.val q
  have next : ∀ n f, ∃ g, r n f g := by
    intro n f
    obtain ⟨g, hg, he⟩ := A.lift step n (bounds n) f.property
    exact ⟨⟨g, hg⟩, he⟩
  obtain ⟨u, _, hu⟩ := successive r ⟨s, hs⟩ next
  exact ⟨fun n => (u n).val, fun n => (u n).property, hu⟩
end Extensions

/-- Compatible torsors of local path classes. The loop tower T in this
argument can be different from the extension tower above. -/
structure Paths (T : GroupTower) (P : Tower) (B : Grp Q) where
  shift : ∀ n, T.X n → P.X n → P.X n
  trivial : ∀ x y : P.X 0, x = y
  one : ∀ n x, shift n (T.g n).one x = x
  comp : ∀ n a b x, shift n ((T.g n).mul a b) x = shift n a (shift n b x)
  free : ∀ n x a b, shift n a x = shift n b x → a = b
  trans : ∀ n x y, ∃ a, shift n a x = y
  down : ∀ n a x, P.down n (shift (n+1) a x) = shift n (T.down n a) (P.down n x)
  act : ∀ n, Q → P.X n → P.X n
  identity : ∀ n x, act n B.one x = x
  product : ∀ n q r x, act n (B.mul q r) x = act n q (act n r x)
  proj : ∀ n q x, P.down n (act (n+1) q x) = act n q (P.down n x)
  lin : ∀ n, Q → T.X n → T.X n
  morph : ∀ n q, Morph (T.g n) (T.g n) (lin n q)
  linearDown : ∀ n q a, T.down n (lin (n+1) q a) = lin n q (T.down n a)
  affine : ∀ n q a x, act n q (shift n a x) = shift n (lin n q a) (act n q x)

namespace Paths
variable {T : GroupTower} {P : Tower} {B : Grp Q} (A : Paths T P B)

theorem linOne (n : Nat) (x : P.X n) (a : T.X n) : A.lin n B.one a = a := by
  apply A.free n x
  have e := A.affine n B.one a x
  rw [A.identity, A.identity] at e
  exact e.symm

theorem linMul (n : Nat) (x : P.X n) (q r : Q) (a : T.X n) :
    A.lin n (B.mul q r) a = A.lin n q (A.lin n r a) := by
  apply A.free n (A.act n (B.mul q r) x)
  rw [← A.affine, A.product, A.affine, A.affine, A.product]

def Fixed (n : Nat) (x : P.X n) : Prop := ∀ q, A.act n q x = x

/-- H¹ input on one nonempty stable subtorsor. Its hypotheses include
stability of the coefficient subgroup and both action and transitivity. -/
def FixedStep (m : Nat) : Prop :=
  ∀ (n : Nat) (S : T.X (n+1) → Prop) (U : P.X (n+1) → Prop),
    Sub (T.g (n+1)) S → BoundedAb (T.g (n+1)) m S →
    (∀ q a, S a → S (A.lin (n+1) q a)) →
    (∃ y, U y) → (∀ q y, U y → U (A.act (n+1) q y)) →
    (∀ a y, S a → U y → U (A.shift (n+1) a y)) →
    (∀ y z, U y → U z → ∃ a, S a ∧ A.shift (n+1) a y = z) →
    ∃ y, U y ∧ A.Fixed (n+1) y

theorem shiftD (n : Nat) (a : T.X n) (x : P.X n) (ha : T.D n a) (hx : P.D n x) :
    P.D n (A.shift n a x) := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hx
  refine ⟨⟨fun i => A.shift i (s.val i) (t.val i), ?_⟩, rfl⟩
  intro i
  rw [A.down, s.property i, t.property i]

/-- Pointwise differences between two threads form a loop thread by freeness. -/
theorem transD (n : Nat) (x y : P.X n) (hx : P.D n x) (hy : P.D n y) :
    ∃ a, T.D n a ∧ A.shift n a x = y := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  let a := fun i => Classical.choose (A.trans i (s.val i) (t.val i))
  have he : ∀ i, A.shift i (a i) (s.val i) = t.val i :=
    fun i => Classical.choose_spec (A.trans i (s.val i) (t.val i))
  refine ⟨a n, ⟨⟨a, ?_⟩, rfl⟩, he n⟩
  intro i
  apply A.free i (s.val i)
  have e := congrArg (P.down i) (he (i+1))
  rw [A.down, s.property i, t.property i] at e
  exact e.trans (he i).symm

theorem stableD (n : Nat) (q : Q) (x : P.X n) (hx : P.D n x) :
    P.D n (A.act n q x) := by
  obtain ⟨s, rfl⟩ := hx
  refine ⟨⟨fun i => A.act i q (s.val i), ?_⟩, rfl⟩
  intro i
  rw [A.proj, s.property i]

theorem stableL (n : Nat) (q : Q) (a : T.X (n+1)) (ha : T.L n a) :
    T.L n (A.lin (n+1) q a) := by
  obtain ⟨⟨s, rfl⟩, hk⟩ := ha
  refine ⟨⟨⟨fun i => A.lin i q (s.val i), ?_⟩, rfl⟩, ?_⟩
  · intro i
    rw [A.linearDown, s.property i]
  · unfold GroupTower.K at *
    rw [A.linearDown, hk, (A.morph _ _).one]

/-- The fibre is taken *inside the image*, never in all path classes. -/
def fibre (P : Tower) (n : Nat) (x : P.X n) (y : P.X (n+1)) : Prop :=
  P.D (n+1) y ∧ P.down n y = x

theorem fibreTrans (n : Nat) (x : P.X n) (y z : P.X (n+1))
    (hy : fibre P n x y) (hz : fibre P n x z) :
    ∃ a, T.L n a ∧ A.shift (n+1) a y = z := by
  obtain ⟨a, ha, he⟩ := A.transD (n+1) y z hy.1 hz.1
  refine ⟨a, ⟨ha, ?_⟩, he⟩
  apply A.free n x
  have e := congrArg (P.down n) he
  rw [A.down, hy.2, hz.2] at e
  exact e.trans (A.one n x).symm

theorem fibreAction (n : Nat) (x : P.X n) (a : T.X (n+1)) (y : P.X (n+1))
    (ha : T.L n a) (hy : fibre P n x y) :
    fibre P n x (A.shift (n+1) a y) := by
  refine ⟨A.shiftD _ _ _ ha.1 hy.1, ?_⟩
  have hk := ha.2
  unfold GroupTower.K at hk
  rw [A.down, hk, hy.2, A.one]

theorem liftFixed {m : Nat} (step : A.FixedStep m) (n : Nat)
    (bound : BoundedAb (T.g (n+1)) m (T.K n)) (x : P.X n)
    (hx : P.D n x) (hfix : A.Fixed n x) :
    ∃ y, fibre P n x y ∧ A.Fixed (n+1) y := by
  have stable : ∀ q y, fibre P n x y → fibre P n x (A.act (n+1) q y) := by
    intro q y hy
    refine ⟨A.stableD _ _ _ hy.1, ?_⟩
    rw [A.proj, hy.2, hfix]
  exact step n _ _ (T.kernelSub n) (T.kernelBound n bound) (A.stableL n)
    (P.onto n x hx) stable (A.fibreAction n x) (A.fibreTrans n x)

theorem fixedThread {m : Nat} (initial : Nonempty P.Thread) (step : A.FixedStep m)
    (bounds : ∀ n, BoundedAb (T.g (n+1)) m (T.K n)) :
    ∃ t : P.Thread, ∀ n, A.Fixed n (t.val n) := by
  obtain ⟨t⟩ := initial
  let S := fun n => {x // P.D n x ∧ A.Fixed n x}
  let x : S 0 := ⟨t.val 0, ⟨t, rfl⟩, fun _ => A.trivial _ _⟩
  let r : ∀ n, S n → S (n+1) → Prop := fun n y z => P.down n z.val = y.val
  have next : ∀ n y, ∃ z, r n y z := by
    intro n y
    obtain ⟨z, hz, hf⟩ := A.liftFixed step n (bounds n) y.val y.property.1 y.property.2
    exact ⟨⟨z, hz.1, hf⟩, hz.2⟩
  obtain ⟨s, _, hs⟩ := successive r x next
  exact ⟨⟨fun n => (s n).val, hs⟩, fun n => (s n).property.2⟩
end Paths

/-- R is a tower of actual representatives (e.g. paths with prescribed
endpoints), P a tower of classes. Repair is the relative lifting input:
the upper representative can be replaced within its class so as to
project to a prescribed lower representative, not merely its class. -/
structure Representatives (R P : Tower) where
  cls : ∀ n, R.X n → P.X n
  onto : ∀ n y, ∃ x, cls n x = y
  proj : ∀ n x, cls n (R.down n x) = P.down n (cls (n+1) x)
  repair : ∀ n x y, cls n (R.down n y) = cls n x →
    ∃ z, cls (n+1) z = cls (n+1) y ∧ R.down n z = x

theorem Representatives.rectify {R P : Tower} (C : Representatives R P) (t : P.Thread) :
    ∃ s : R.Thread, ∀ n, C.cls n (s.val n) = t.val n := by
  let S := fun n => {x // C.cls n x = t.val n}
  let r : ∀ n, S n → S (n+1) → Prop := fun n y z => R.down n z.val = y.val
  have next : ∀ n x, ∃ z, r n x z := by
    intro n x
    obtain ⟨y, hy⟩ := C.onto (n+1) (t.val (n+1))
    have h : C.cls n (R.down n y) = C.cls n x.val := by
      rw [C.proj, hy, t.property n, x.property]
    obtain ⟨z, hz, he⟩ := C.repair n _ _ h
    exact ⟨⟨z, hz.trans hy⟩, he⟩
  obtain ⟨x, hx⟩ := C.onto 0 (t.val 0)
  obtain ⟨s, _, hs⟩ := successive r ⟨x, hx⟩ next
  exact ⟨⟨fun n => (s n).val, hs⟩, fun n => (s n).property⟩

/-- Fixed classes admit compatible representatives under the repair input.
No strict fixedness of the individual representatives is asserted. -/
theorem fixedClassesRectified {T : GroupTower} {R P : Tower} {B : Grp Q}
    (A : Paths T P B) (C : Representatives R P) {m : Nat}
    (initial : Nonempty P.Thread) (step : A.FixedStep m)
    (bounds : ∀ n, BoundedAb (T.g (n+1)) m (T.K n)) :
    ∃ s : R.Thread, ∀ n, A.Fixed n (C.cls n (s.val n)) := by
  obtain ⟨t, ht⟩ := A.fixedThread initial step bounds
  obtain ⟨s, hs⟩ := C.rectify t
  exact ⟨s, fun n => by rw [hs]; exact ht n⟩

end C325.Threads

#print axioms C325.Threads.successive
#print axioms C325.Threads.Tower.Thread
#print axioms C325.Threads.Tower.D
#print axioms C325.Threads.Tower.restrict
#print axioms C325.Threads.Tower.onto
#print axioms C325.Threads.Grp.cancelLeft
#print axioms C325.Threads.Grp.rightInverse
#print axioms C325.Threads.Grp.cancelRight
#print axioms C325.Threads.Grp.invOne
#print axioms C325.Threads.Grp.invInv
#print axioms C325.Threads.Grp.invMul
#print axioms C325.Threads.Morph.of_mul
#print axioms C325.Threads.Grp.pow
#print axioms C325.Threads.BoundedAb.shrink
#print axioms C325.Threads.GroupTower.imageSub
#print axioms C325.Threads.GroupTower.K
#print axioms C325.Threads.GroupTower.L
#print axioms C325.Threads.GroupTower.kernelSub
#print axioms C325.Threads.GroupTower.kernelBound
#print axioms C325.Threads.Extensions.Liftable
#print axioms C325.Threads.Extensions.ontoQuotient
#print axioms C325.Threads.Extensions.SplitStep
#print axioms C325.Threads.Extensions.start
#print axioms C325.Threads.Extensions.pull
#print axioms C325.Threads.Extensions.pullSub
#print axioms C325.Threads.Extensions.lift
#print axioms C325.Threads.Extensions.compatible
#print axioms C325.Threads.Paths.linOne
#print axioms C325.Threads.Paths.linMul
#print axioms C325.Threads.Paths.Fixed
#print axioms C325.Threads.Paths.FixedStep
#print axioms C325.Threads.Paths.shiftD
#print axioms C325.Threads.Paths.transD
#print axioms C325.Threads.Paths.stableD
#print axioms C325.Threads.Paths.stableL
#print axioms C325.Threads.Paths.fibre
#print axioms C325.Threads.Paths.fibreTrans
#print axioms C325.Threads.Paths.fibreAction
#print axioms C325.Threads.Paths.liftFixed
#print axioms C325.Threads.Paths.fixedThread
#print axioms C325.Threads.Representatives.rectify
#print axioms C325.Threads.fixedClassesRectified
/-!
Bridge, to be checked after Affine and Threads.
No extra cohomology hypotheses: build both one-step theorems on the
actual bounded abelian subgroups. Integer scalar multiplication is derived
from the abelian group laws, including for negative Bezout coefficients.
-/

namespace C325.Bridge
open C325.Threads

class Ab (A : Type) extends Zero A, Add A, Neg A where
  assoc : ∀ x y z : A, (x + y) + z = x + (y + z)
  comm : ∀ x y : A, x + y = y + x
  addZero : ∀ x : A, x + 0 = x
  addNeg : ∀ x : A, x + (-x) = 0

variable {A : Type} [Ab A]

theorem zeroAdd (x : A) : 0 + x = x := by rw [Ab.comm, Ab.addZero]

theorem cancel (x y z : A) (e : x + z = y + z) : x = y := by
  have h := congrArg (fun a => a + (-z)) e
  simp only [Ab.assoc, Ab.addNeg, Ab.addZero] at h
  exact h

def repeatPlus (x : A) : Nat → A
  | 0 => 0
  | n+1 => x + repeatPlus x n

def scale (i : Int) (x : A) : A :=
  match i with
  | .ofNat n => repeatPlus x n
  | .negSucc n => repeatPlus (-x) (n+1)

theorem scaleSucc (a : Int) (x : A) : scale (a+1) x = scale a x + x := by
  cases a with
  | ofNat n =>
      change x + repeatPlus x n = repeatPlus x n + x
      exact Ab.comm _ _
  | negSucc n =>
      cases n with
      | zero =>
          change (0 : A) = (-x + 0) + x
          rw [Ab.addZero, Ab.comm, Ab.addNeg]
      | succ k =>
          change repeatPlus (-x) (k+1) = (-x + repeatPlus (-x) (k+1)) + x
          rw [Ab.comm _ x, ← Ab.assoc, Ab.addNeg, zeroAdd]

theorem allIntegers {P : Int → Prop} (z : P 0)
    (step : ∀ i, P i ↔ P (i+1)) (i : Int) : P i := by
  cases i with
  | ofNat n =>
      induction n with
      | zero => exact z
      | succ j ih => exact (step (.ofNat j)).mp ih
  | negSucc n =>
      induction n with
      | zero => exact (step (.negSucc 0)).mpr z
      | succ j ih => exact (step (.negSucc (j+1))).mpr ih

theorem bySucc (f k : Int → A) (d : A) (z : f 0 = k 0)
    (hf : ∀ i, f (i+1) = f i + d) (hk : ∀ i, k (i+1) = k i + d)
    (i : Int) : f i = k i := by
  refine allIntegers (P := fun j => f j = k j) z ?_ i
  intro j
  rw [hf, hk]
  exact ⟨fun h => congrArg (fun x => x + d) h, cancel _ _ _⟩

theorem sumScale (a b : Int) (x : A) : scale (a+b) x = scale a x + scale b x := by
  refine bySucc (fun i => scale (a+i) x) (fun i => scale a x + scale i x) x ?_ ?_ ?_ b
  · rw [Int.add_zero]; exact (Ab.addZero _).symm
  · intro i; rw [← Int.add_assoc, scaleSucc]
  · intro i; rw [scaleSucc, Ab.assoc]

theorem prodScale (a b : Int) (x : A) : scale (a*b) x = scale a (scale b x) := by
  refine bySucc (fun i => scale (i*b) x) (fun i => scale i (scale b x)) (scale b x)
    ?_ ?_ (fun i => scaleSucc i _) a
  · rw [Int.zero_mul]; rfl
  · intro i; rw [Int.add_mul, Int.one_mul, sumScale]

theorem scalePlus (a : Int) (x y : A) : scale a (x+y) = scale a x + scale a y := by
  refine bySucc (fun i => scale i (x+y)) (fun i => scale i x + scale i y) (x+y)
    (Ab.addZero (0:A)).symm (fun i => scaleSucc i _) ?_ a
  intro i
  rw [scaleSucc, scaleSucc, Ab.assoc, ← Ab.assoc x, Ab.comm x (scale i y),
    Ab.assoc (scale i y), ← Ab.assoc]

theorem scaleZero (a : Int) : scale a (0:A) = 0 := by
  refine bySucc (fun i => scale i (0:A)) (fun _ => 0) 0 rfl
    (fun i => scaleSucc i _) (fun _ => (Ab.addZero _).symm) a

theorem mapScale (f : A → A) (h : f 0 = 0) (p : ∀ x y, f (x+y) = f x + f y)
    (a : Int) (x : A) : f (scale a x) = scale a (f x) := by
  refine bySucc (fun i => f (scale i x)) (fun i => scale i (f x)) (f x) h
    ?_ (fun i => scaleSucc i _) a
  intro i; rw [scaleSucc, p]

variable {Q X : Type} {B : Grp Q} {G : Grp X} {m : Nat} {S : X → Prop}

/-- For a listing of Q without repetition this is the usual Bezout input. -/
structure FiniteData (B : Grp Q) (m : Nat) where
  elts : List Q
  perm : ∀ g : Q, (elts.map (B.mul g)).Perm elts
  r : Int
  t : Int
  bezout : r * (elts.length : Int) + t * (m : Int) = 1

@[instance_reducible] def subgroupAb (s : Sub G S) (b : BoundedAb G m S) : Ab {x // S x} where
  zero := ⟨G.one, s.one⟩
  add a d := ⟨G.mul a.val d.val, s.mul _ _ a.property d.property⟩
  neg a := ⟨G.inv a.val, s.inv _ a.property⟩
  assoc a d e := Subtype.ext (G.assoc a.val d.val e.val)
  comm a d := Subtype.ext (b.comm _ _ a.property d.property)
  addZero a := Subtype.ext (G.right a.val)
  addNeg a := Subtype.ext (G.rightInverse a.val)

theorem subgroupKill (s : Sub G S) (b : BoundedAb G m S) (a : {x // S x}) :
    letI := subgroupAb s b
    scale (m : Int) a = 0 := by
  letI := subgroupAb s b
  have hp : ∀ n, (repeatPlus a n).val = G.pow a.val n := by
    intro n
    induction n with
    | zero => rfl
    | succ j ih => exact congrArg (G.mul a.val) ih
  exact Subtype.ext ((hp m).trans (b.killed a.val a.property))

def system (d : FiniteData B m) (s : Sub G S) (b : BoundedAb G m S)
    (act : Q → {x // S x} → {x // S x})
    (prod : ∀ g h x, act (B.mul g h) x = act g (act h x))
    (zero : ∀ g x, x.val = G.one → (act g x).val = G.one)
    (add : ∀ g x y z, z.val = G.mul x.val y.val →
      (act g z).val = G.mul (act g x).val (act g y).val) :
    letI : Mul Q := ⟨B.mul⟩
    letI := subgroupAb s b
    letI : SMul Int {x // S x} := ⟨scale⟩
    Affine.System Q {x // S x} := by
  letI : Mul Q := ⟨B.mul⟩
  letI := subgroupAb s b
  letI : SMul Int {x // S x} := ⟨scale⟩
  have az : ∀ g, act g 0 = 0 := fun g => Subtype.ext (zero g _ rfl)
  have aa : ∀ g x y, act g (x+y) = act g x + act g y :=
    fun g x y => Subtype.ext (add g x y _ rfl)
  exact {
    mulAssoc := B.assoc, elts := d.elts, perm := d.perm,
    assoc := Ab.assoc, comm := Ab.comm, addZero := Ab.addZero, addNeg := Ab.addNeg,
    addScale := sumScale, mulScale := prodScale, scaleAdd := scalePlus,
    oneScale := fun x => Ab.addZero x, zeroScale := fun _ => rfl, scaleZero := scaleZero,
    act := act, actMul := prod, actZero := az, actAdd := aa,
    actScale := fun g => mapScale _ (az g) (aa g),
    m := (m:Int), kill := subgroupKill s b, r := d.r, t := d.t, bezout := d.bezout
  }

/-- Build the extension on an arbitrary subgroup surjecting onto B. The
section u chosen below is initially only a function. Its action descends
to B by commutativity of the kernel, not by multiplicativity of u. -/
theorem finiteSplit (d : FiniteData B m) {p : X → Q} (hp : Morph G B p)
    (s : Sub G S) (onto : ∀ q, ∃ a, S a ∧ p a = q)
    (b : BoundedAb G m (fun a => S a ∧ p a = B.one)) :
    ∃ t, Morph B G t ∧ ∀ q, S (t q) ∧ p (t q) = q := by
  let K := fun a => S a ∧ p a = B.one
  have sk : Sub G K := by
    constructor
    · exact ⟨s.one, hp.one⟩
    · rintro x y ⟨hx, px⟩ ⟨hy, py⟩
      exact ⟨s.mul _ _ hx hy, by rw [hp.mul, px, py, B.left]⟩
    · rintro x ⟨hx, px⟩
      exact ⟨s.inv _ hx, by rw [hp.inv, px, B.invOne]⟩
  let u := fun q => Classical.choose (onto q)
  have su : ∀ q, S (u q) := fun q => (Classical.choose_spec (onto q)).1
  have pu : ∀ q, p (u q) = q := fun q => (Classical.choose_spec (onto q)).2
  let V := {x // K x}
  let act : Q → V → V := fun q x =>
    ⟨G.mul (G.mul (u q) x.val) (G.inv (u q)),
     s.mul _ _ (s.mul _ _ (su q) x.property.1) (s.inv _ (su q)),
     by rw [hp.mul, hp.mul, hp.inv, x.property.2, B.right, B.rightInverse]⟩
  have turn : ∀ q (x : V), G.mul (act q x).val (u q) = G.mul (u q) x.val := by
    intro q x
    change G.mul (G.mul (G.mul (u q) x.val) (G.inv (u q))) (u q) = _
    rw [G.assoc, G.inverse, G.right]
  let c : Q → Q → V := fun q r =>
    ⟨G.mul (G.mul (u q) (u r)) (G.inv (u (B.mul q r))),
     s.mul _ _ (s.mul _ _ (su q) (su r)) (s.inv _ (su _)),
     by rw [hp.mul, hp.mul, hp.inv, pu, pu, pu, B.rightInverse]⟩
  have fac : ∀ q r, G.mul (c q r).val (u (B.mul q r)) = G.mul (u q) (u r) := by
    intro q r
    change G.mul (G.mul (G.mul (u q) (u r)) (G.inv (u (B.mul q r)))) (u (B.mul q r)) = _
    rw [G.assoc, G.inverse, G.right]
  have prod : ∀ q r x, act (B.mul q r) x = act q (act r x) := by
    intro q r x
    apply Subtype.ext
    apply G.cancelRight (c q r).val
    apply G.cancelRight (u (B.mul q r))
    rw [b.comm _ _ (act (B.mul q r) x).property (c q r).property,
      G.assoc, turn, ← G.assoc, fac, G.assoc, ← turn r, ← G.assoc, ← turn q,
      G.assoc, ← fac, ← G.assoc]
  have az : ∀ q (x : V), x.val = G.one → (act q x).val = G.one := by
    intro q x hx
    apply G.cancelRight (u q)
    rw [turn, hx, G.right, G.left]
  have aa : ∀ q (x y z : V), z.val = G.mul x.val y.val →
      (act q z).val = G.mul (act q x).val (act q y).val := by
    intro q x y z hz
    apply G.cancelRight (u q)
    rw [turn, hz, ← G.assoc, ← turn q x, G.assoc, ← turn q y, ← G.assoc]
  letI : Mul Q := ⟨B.mul⟩
  letI : Mul X := ⟨G.mul⟩
  letI : Ab V := subgroupAb sk b
  letI : SMul Int V := ⟨scale⟩
  let M := system d sk b act prod az aa
  let D : Affine.Extension M X := {
    project := p
    lift := fun q x => G.mul x.val (u q)
    defect := c
    projectLift := fun q x => by rw [hp.mul, x.property.2, B.left, pu]
    faithful := fun q _ _ he => Subtype.ext (G.cancelRight (u q) he)
    assoc := G.assoc
    mulLift := by
      intro q r x y
      change G.mul (G.mul x.val (u q)) (G.mul y.val (u r)) =
        G.mul (G.mul (G.mul x.val (act q y).val) (c q r).val) (u (B.mul q r))
      rw [G.assoc _ (c q r).val, fac, G.assoc, ← G.assoc (u q), ← turn,
        G.assoc (act q y).val, G.assoc x.val (act q y).val]
  }
  refine ⟨Affine.splitting M D, Morph.of_mul (fun g h => (Affine.splittingMul M D g h).symm), fun q => ?_⟩
  exact ⟨s.mul _ _ ((-(Affine.primitive M c q)) : V).property.1 (su q),
    Affine.splittingProjects M D q⟩

theorem splitStep {T : GroupTower} (d : FiniteData B m) (F : Extensions T B) :
    F.SplitStep m := by
  intro n H hs onto hb
  exact finiteSplit d (F.hom (n+1)) hs onto hb

theorem compatible {T : GroupTower} (d : FiniteData B m)
    (F : Extensions T B) (h : F.Liftable)
    (bounds : ∀ n, BoundedAb (T.g (n+1)) m (T.K n)) :
    ∃ s : ∀ n, Q → T.X n, (∀ n, F.Section n (s n)) ∧
      ∀ n q, T.down n (s (n+1) q) = s n q :=
  F.compatible h (splitStep d F) bounds

/-- Build a coordinate origin inside the stable fibre. Freeness forces the
translations to form a cocycle, so finite averaging fixes a point there. -/
theorem fixedStep {T : GroupTower} {P : Tower} (d : FiniteData B m)
    (p : Paths T P B) : p.FixedStep m := by
  intro n S U s b stable ne qu su trans
  obtain ⟨x, hx⟩ := ne
  let V := {a // S a}
  letI : Mul Q := ⟨B.mul⟩
  letI := subgroupAb s b
  letI : SMul Int V := ⟨scale⟩
  let lin : Q → V → V := fun q a => ⟨p.lin (n+1) q a.val, stable q _ a.property⟩
  have prod : ∀ g h a, lin (B.mul g h) a = lin g (lin h a) :=
    fun g h a => Subtype.ext (p.linMul _ x g h a.val)
  have zero : ∀ g a, a.val = (T.g (n+1)).one → (lin g a).val = (T.g (n+1)).one := by
    intro g a e
    exact (congrArg (p.lin (n+1) g) e).trans (p.morph _ g).one
  have add : ∀ g a c v, v.val = (T.g (n+1)).mul a.val c.val →
      (lin g v).val = (T.g (n+1)).mul (lin g a).val (lin g c).val := by
    intro g a c v e
    exact (congrArg (p.lin (n+1) g) e).trans ((p.morph _ g).mul _ _)
  let M : Affine.System Q V := system d s b lin prod zero add
  have choose : ∀ g, ∃ a : V, p.shift (n+1) a.val x = p.act (n+1) g x := by
    intro g
    obtain ⟨a, ha, e⟩ := trans _ _ hx (qu g _ hx)
    exact ⟨⟨a, ha⟩, e⟩
  let c : Q → V := fun g => Classical.choose (choose g)
  have hc : ∀ g, p.shift (n+1) (c g).val x = p.act (n+1) g x :=
    fun g => Classical.choose_spec (choose g)
  have affine : ∀ g (a : V), p.act (n+1) g (p.shift (n+1) a.val x) =
      p.shift (n+1) (c g + M.act g a).val x := by
    intro g a
    rw [p.affine, ← hc, ← p.comp, Ab.comm (c g)]
    rfl
  have cocycle : ∀ g h, c (g * h) = c g + M.act g (c h) := by
    intro g h
    apply Subtype.ext
    apply p.free (n+1) x
    rw [hc, ← affine, hc]
    exact p.product _ g h x
  let y : V := Affine.mean M c
  refine ⟨p.shift (n+1) y.val x, su _ _ y.property hx, fun g => ?_⟩
  rw [affine, show c g + M.act g y = y from Affine.affineFixed M c cocycle g]

theorem fixedThread {T : GroupTower} {P : Tower} (d : FiniteData B m)
    (p : Paths T P B) (initial : Nonempty P.Thread)
    (bounds : ∀ n, BoundedAb (T.g (n+1)) m (T.K n)) :
    ∃ t : P.Thread, ∀ n, p.Fixed n (t.val n) :=
  p.fixedThread initial (fixedStep d p) bounds

theorem fixedClassesRectified {T : GroupTower} {R P : Tower} (d : FiniteData B m)
    (p : Paths T P B) (C : Representatives R P) (initial : Nonempty P.Thread)
    (bounds : ∀ n, BoundedAb (T.g (n+1)) m (T.K n)) :
    ∃ s : R.Thread, ∀ n, p.Fixed n (C.cls n (s.val n)) :=
  Threads.fixedClassesRectified p C initial (fixedStep d p) bounds
end C325.Bridge
#print axioms C325.Bridge.zeroAdd
#print axioms C325.Bridge.cancel
#print axioms C325.Bridge.repeatPlus
#print axioms C325.Bridge.scale
#print axioms C325.Bridge.scaleSucc
#print axioms C325.Bridge.allIntegers
#print axioms C325.Bridge.bySucc
#print axioms C325.Bridge.sumScale
#print axioms C325.Bridge.prodScale
#print axioms C325.Bridge.scalePlus
#print axioms C325.Bridge.scaleZero
#print axioms C325.Bridge.mapScale
#print axioms C325.Bridge.subgroupAb
#print axioms C325.Bridge.subgroupKill
#print axioms C325.Bridge.system
#print axioms C325.Bridge.finiteSplit
#print axioms C325.Bridge.splitStep
#print axioms C325.Bridge.compatible
#print axioms C325.Bridge.fixedStep
#print axioms C325.Bridge.fixedThread
#print axioms C325.Bridge.fixedClassesRectified
