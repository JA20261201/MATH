import Std

/- Rank comparison for the alternating diagram. R is the retained
   A-space; E adjoins the extra vectors from persistent backward pairs.
   Predicates stand for subspaces. We isolate exactly which dimension
   identities and path counts are used. -/
namespace Charge

variable {A B : Type} [Zero A] [Zero B] [Add A] [Add B]

structure Diagram (A B : Type) [Zero A] [Zero B] [Add A] [Add B] where
  D : B → A → Prop
  G : A → B → Prop
  p : A → B
  q : B → A
  p0 : p 0 = 0
  q0 : q 0 = 0
  add0 : ∀ b : B, b + 0 = b
  addP : ∀ x y, p (x+y) = p x + p y
  pq : ∀ b, p (q b) = 0
  qp : ∀ a, q (p a) = 0
  move : ∀ {a b}, G a b → D (p a) (q b)
  R : A → Prop
  E : A → Prop
  r0 : R 0
  extend : ∀ {a}, R a → E a
  split : ∀ {a}, E a → ∃ x b, R x ∧ a = x + q b
  outgoing : ∀ {a}, R a → ∃ b, G a b

variable (s : Diagram A B)

/- The graph on representatives is functional and injective modulo
   the two null spaces. No choice of linear section is required. -/
theorem classIff [Sub A] [Sub B]
    (ssA : ∀ x : A, x-x=0) (ssB : ∀ x : B, x-x=0)
    (szA : ∀ x : A, x-0=x) (szB : ∀ x : B, x-0=x)
    (dif : ∀ {x y z w}, s.D x y → s.D z w → s.D (x-z) (y-w))
    {x z : B} {y w : A} (h : s.D x y) (k : s.D z w) :
    s.D (x-z) 0 ↔ s.D 0 (y-w) := by
  have hdiff := dif h k
  constructor
  · intro hx
    simpa only [ssB, szA] using dif hdiff hx
  · intro hy
    simpa only [ssA, szB] using dif hdiff hy

def fullP (b : B) := ∃ a, s.p a = b
def fullQ (a : A) := ∃ b, s.q b = a
def W (b : B) := ∃ a, s.E a ∧ s.p a = b
def C (b : B) := s.D b 0
def heads (a : A) := fullQ s a ∧ s.D 0 a
def tails (a : A) := ∃ b, C s b ∧ s.q b = a

theorem image (b : B) : W s b ↔ ∃ a, s.R a ∧ s.p a = b := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨x,y,hx,rfl⟩ := s.split ha
    exact ⟨x,hx,by rw [s.addP, s.pq, s.add0]⟩
  · rintro ⟨a,ha,hp⟩
    exact ⟨a,s.extend ha,hp⟩

/- Restrict the graph of D to W × im(q). The two projections
   recover the same comparison as the quotient map in the paper. -/
def link (b : B) (a : A) := W s b ∧ fullQ s a ∧ s.D b a
def left (b : B) := ∃ a, link s b a
def right (a : A) := ∃ b, link s b a

theorem leftIff (b : B) : left s b ↔ W s b := by
  constructor
  · rintro ⟨_,h,_,_⟩
    exact h
  · intro h
    obtain ⟨x,hx,rfl⟩ := (image s b).mp h
    obtain ⟨y,hy⟩ := s.outgoing hx
    exact ⟨s.q y,h,⟨y,rfl⟩,s.move hy⟩

theorem rightLe {a : A} (h : right s a) : fullQ s a := by
  obtain ⟨_,_,ha,_⟩ := h
  exact ha

theorem vertical (a : A) : link s 0 a ↔ heads s a := by
  have h : W s 0 := ⟨0,s.extend s.r0,s.p0⟩
  exact ⟨fun e => e.2,fun e => ⟨h,e⟩⟩

theorem horizontal (b : B) : link s b 0 ↔ W s b ∧ C s b :=
  ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,⟨0,s.q0⟩,e.2⟩⟩

theorem horizontalLoss {b : B} (h : link s b 0) : C s b ∧ s.q b = 0 := by
  obtain ⟨⟨a,_,rfl⟩,hc⟩ := (horizontal s b).mp h
  exact ⟨hc,s.qp a⟩

/- Inputs: dimensions monotone on the subspaces used below (one can take
   dimension of span on arbitrary predicates); rank-nullity on p, p|E,
   q|C and on the two coordinate projections from the same link. -/
structure Dimensions (s : Diagram A B) where
  a : (A → Prop) → Nat
  b : (B → Prop) → Nat
  monoA : ∀ {U V}, (∀ x, U x → V x) → a U ≤ a V
  monoB : ∀ {U V}, (∀ x, U x → V x) → b U ≤ b V
  allP : a (fun _ => True) = b (fullP s) + a (fun x => s.p x = 0)
  partP : a s.E = b (W s) + a (fun x => s.E x ∧ s.p x = 0)
  partQ : b (C s) = a (tails s) + b (fun x => C s x ∧ s.q x = 0)
  proj : b (left s) + a (link s 0) = a (right s) + b (fun x => link s x 0)

variable (v : Dimensions s)

theorem linkBound :
    v.b (W s) + v.a (heads s) + v.a (tails s) ≤ v.a (fullQ s) + v.b (C s) := by
  have h₁ : v.b (W s) ≤ v.b (left s) :=
    v.monoB fun x => (leftIff s x).mpr
  have h₂ : v.a (heads s) ≤ v.a (link s 0) :=
    v.monoA fun x => (vertical s x).mpr
  have h₃ : v.a (right s) ≤ v.a (fullQ s) :=
    v.monoA fun _ h => rightLe s h
  have h₄ : v.b (fun x => link s x 0) ≤ v.b (fun x => C s x ∧ s.q x = 0) :=
    v.monoB fun _ h => horizontalLoss s h
  have h₅ := v.proj
  have h₆ := v.partQ
  omega

theorem loss :
    v.b (fullP s) + v.a s.E + v.a (heads s) + v.a (tails s) ≤
    v.a (fun _ => True) + v.a (fullQ s) + v.b (C s) := by
  have hk : v.a (fun x => s.E x ∧ s.p x = 0) ≤ v.a (fun x => s.p x = 0) :=
    v.monoA fun _ h => h.2
  have h := linkBound s v
  have i := v.allP
  have j := v.partP
  omega

/- r = t+4. The hypotheses below are the path counts and independence
   consequences, not a formalization of the preceding choice of paths.
   ar, br are the dimensions of the original retained spans. -/
def cost (t : Nat) := v.a (fun _ => True) + v.b (fun _ => True) -
    v.b (fullP s) + (t+1)*v.a (fullQ s)

theorem residual (t ar br j : Nat) (extra : v.a s.E = ar+j) :
    cost s v t + (br + v.b (C s)) ≥
    ar+br + t*v.a (fullQ s) + v.a (heads s) + v.a (tails s) + j +
      v.b (fun _ => True) := by
  have h := loss s v
  rw [cost, Nat.succ_mul]
  omega

theorem lower (t ar br m F d j : Nat)
    (extra : v.a s.E = ar+j)
    (ret : br + v.b (C s) ≤ v.b (fun _ => True))
    (forced : m ≤ v.a (fullQ s))
    (forward : F ≤ v.a (heads s))
    (terminal : d ≤ v.a (tails s)) :
    ar+br + t*m + F + d + j ≤ cost s v t := by
  have h := residual s v t ar br j extra
  have u := Nat.mul_le_mul_left t forced
  omega

theorem rigid (t ar br m F d j : Nat)
    (extra : v.a s.E = ar+j)
    (ret : br + v.b (C s) ≤ v.b (fun _ => True))
    (forced : m ≤ v.a (fullQ s))
    (forward : F ≤ v.a (heads s))
    (terminal : d ≤ v.a (tails s))
    (optimal : cost s v t ≤ ar+br + t*m + F + d + j) :
    br + v.b (C s) = v.b (fun _ => True) ∧
    v.a (heads s) = F ∧ v.a (tails s) = d ∧
    (0 < t → v.a (fullQ s) = m) := by
  have h := residual s v t ar br j extra
  have u := Nat.mul_le_mul_left t forced
  refine ⟨by omega,by omega,by omega,?_⟩
  intro ht
  by_cases eq : v.a (fullQ s) = m
  · exact eq
  · have k := Nat.mul_le_mul_left t (show m+1 ≤ v.a (fullQ s) by omega)
    rw [Nat.mul_succ] at k
    omega

end Charge
#print axioms Charge.classIff
#print axioms Charge.fullP
#print axioms Charge.fullQ
#print axioms Charge.W
#print axioms Charge.C
#print axioms Charge.heads
#print axioms Charge.tails
#print axioms Charge.image
#print axioms Charge.link
#print axioms Charge.left
#print axioms Charge.right
#print axioms Charge.leftIff
#print axioms Charge.rightLe
#print axioms Charge.vertical
#print axioms Charge.horizontal
#print axioms Charge.horizontalLoss
#print axioms Charge.linkBound
#print axioms Charge.loss
#print axioms Charge.cost
#print axioms Charge.residual
#print axioms Charge.lower
#print axioms Charge.rigid
