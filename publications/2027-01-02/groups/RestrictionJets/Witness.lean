import Std

/-!
Rank witnesses for maps into and out of a trivial module.

Coeff K n is the binary tree of coefficients of squarefree monomials
in n variables. At each fork (a,b) stands for a + Y b. Multiplying
by Y discards b and places a on the right. The starting number of
variables below is n+1, so the top and constant coordinates differ.

Only the displayed scalar identities and surjectivity of multiplication
by c are needed. Over a field of characteristic two the latter holds
for nonzero c. The differential on the extra generator is prescribed.
Homology uses the quotient of cycles by adding boundaries. The
conclusions are statements about the induced functions; the assignment
of the underlying modules to the required Tor classes is external.
-/

namespace Witness

class Scalars (K : Type) extends Zero K, Add K, Mul K where
  addZ : ∀ x : K, x + 0 = x
  twice : ∀ x : K, x + x = 0
  zMul : ∀ x : K, 0 * x = 0
  mulZ : ∀ x : K, x * 0 = 0

variable {K : Type} [Scalars K]
open Scalars

def Coeff (K : Type) : Nat → Type
  | 0 => K
  | n+1 => Coeff K n × Coeff K n

def nilB : (n : Nat) → Coeff K n
  | 0 => (0 : K)
  | n+1 => (nilB n, nilB n)

def plusB : (n : Nat) → Coeff K n → Coeff K n → Coeff K n
  | 0, a, b => @Add.add K _ a b
  | n+1, (a,b), (d,e) => (plusB n a d, plusB n b e)

def soc : (n : Nat) → K → Coeff K n
  | 0, x => x
  | n+1, x => (nilB n, soc n x)

def constB : (n : Nat) → K → Coeff K n
  | 0, x => x
  | n+1, x => (constB n x, nilB n)

def aug : (n : Nat) → Coeff K n → K
  | 0, x => x
  | n+1, (x,_) => aug n x

def top : (n : Nat) → Coeff K n → K
  | 0, x => x
  | n+1, (_,x) => top n x

/-- Multiply by c times the product of all n distinct variables. -/
def prodOp (c : K) : (n : Nat) → Coeff K n → Coeff K n
  | 0, x => @Mul.mul K _ c x
  | n+1, (x,_) => (nilB n, prodOp c n x)

theorem plus_nil (n : Nat) (x : Coeff K n) : plusB n x (nilB n) = x := by
  induction n with
  | zero => exact addZ (K := K) x
  | succ n ih =>
    rcases x with ⟨a,b⟩
    rw [nilB, plusB, ih, ih]

theorem soc_nil (n : Nat) : soc n (0 : K) = nilB n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [soc, nilB, ih]

theorem plus_soc (n : Nat) (x y : K) :
    plusB n (soc n x) (soc n y) = soc n (x+y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [soc, soc, plusB, plus_nil, ih, soc]

theorem top_soc (n : Nat) (x : K) : top n (soc n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem aug_const (n : Nat) (x : K) : aug n (constB n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem aug_nil (n : Nat) : aug n (nilB n) = (0 : K) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem aug_soc (n : Nat) (x : K) : aug (n+1) (soc (n+1) x) = 0 :=
  aug_nil n

theorem prod_formula (c : K) (n : Nat) (x : Coeff K n) :
    prodOp c n x = soc n (c * aug n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨a,b⟩
    rw [prodOp, ih, aug]
    rfl

theorem prod_sq (c : K) (n : Nat) (x : Coeff K (n+1)) :
    prodOp c (n+1) (prodOp c (n+1) x) = nilB (n+1) := by
  rw [prod_formula, prod_formula, aug_soc, mulZ, soc_nil]

def Rel {V : Type} (d : V → V) (z : V) (plus : V → V → V)
    (x y : {a : V // d a = z}) : Prop :=
  ∃ b, plus x.val (d b) = y.val

def Homology {V : Type} (d : V → V) (z : V) (plus : V → V → V) :=
  Quot (Rel d z plus)

def plusM (n : Nat) (x y : Coeff K n × K) : Coeff K n × K :=
  (plusB n x.1 y.1, x.2 + y.2)

def opM (c : K) (n : Nat) (x : Coeff K n × K) : Coeff K n × K :=
  (plusB n (soc n x.2) (prodOp c n x.1), 0)

theorem op_formula (c : K) (n : Nat) (x : Coeff K n × K) :
    opM c n x = (soc n (x.2 + c * aug n x.1), 0) := by
  rw [opM, prod_formula, plus_soc]

theorem op_sq (c : K) (n : Nat) (x : Coeff K (n+1) × K) :
    opM c (n+1) (opM c (n+1) x) = (nilB (n+1), 0) := by
  rw [op_formula, op_formula]
  dsimp only
  rw [aug_soc, mulZ, addZ, soc_nil]

def project (c : K) (n : Nat) :
    Homology (opM c (n+1)) (nilB (n+1), 0) (plusM (n+1)) → K :=
  Quot.lift (fun x => x.val.2) (by
    intro x y h
    obtain ⟨b,hb⟩ := h
    rw [← hb]
    exact (addZ x.val.2).symm)

theorem project_zero (n : Nat) (x : Homology (opM (0 : K) (n+1))
    (nilB (n+1), 0) (plusM (n+1))) : project (0 : K) n x = 0 := by
  refine Quot.inductionOn x ?_
  intro y
  rcases y with ⟨y,h⟩
  change y.2 = 0
  rw [op_formula, zMul, addZ, ← soc_nil] at h
  have a := congrArg (fun u => top (n+1) u.1) h
  dsimp only at a
  rwa [top_soc, top_soc] at a

theorem project_onto (c : K) (n : Nat)
    (hc : Function.Surjective (fun a : K => c * a)) :
    Function.Surjective (project c n) := by
  intro x
  obtain ⟨a,ha⟩ := hc x
  change c * a = x at ha
  have h : opM c (n+1) (constB (n+1) a, x) = (nilB (n+1), 0) := by
    rw [op_formula]
    dsimp only
    rw [aug_const, ha, twice, soc_nil]
  exact ⟨Quot.mk _ ⟨_,h⟩, rfl⟩

theorem soc_cycle (c : K) (n : Nat) (x : K) :
    prodOp c (n+1) (soc (n+1) x) = nilB (n+1) := by
  rw [prod_formula, aug_soc, mulZ, soc_nil]

def includeSoc (c : K) (n : Nat) (x : K) :
    Homology (prodOp c (n+1)) (nilB (n+1)) (plusB (n+1)) :=
  Quot.mk _ ⟨_, soc_cycle c n x⟩

def recover (n : Nat) :
    Homology (prodOp (0 : K) (n+1)) (nilB (n+1)) (plusB (n+1)) → K :=
  Quot.lift (fun x => top (n+1) x.val) (by
    intro x y h
    obtain ⟨b,hb⟩ := h
    rw [prod_formula, zMul, soc_nil, plus_nil] at hb
    rw [hb])

theorem include_injective (n : Nat) : Function.Injective (includeSoc (0 : K) n) := by
  intro x y h
  have a := congrArg (recover n) h
  change top (n+1) (soc (n+1) x) = top (n+1) (soc (n+1) y) at a
  rwa [top_soc, top_soc] at a

theorem include_zero (c : K) (n : Nat)
    (hc : Function.Surjective (fun a : K => c * a)) (x : K) :
    includeSoc c n x = includeSoc c n 0 := by
  obtain ⟨a,ha⟩ := hc x
  change c * a = x at ha
  apply Quot.sound
  refine ⟨constB (n+1) a, ?_⟩
  change plusB (n+1) (soc (n+1) x) (prodOp c (n+1) (constB (n+1) a)) = soc (n+1) 0
  rw [prod_formula, aug_const, ha, plus_soc, twice]

end Witness
#print axioms Witness.Coeff
#print axioms Witness.nilB
#print axioms Witness.plusB
#print axioms Witness.soc
#print axioms Witness.constB
#print axioms Witness.aug
#print axioms Witness.top
#print axioms Witness.prodOp
#print axioms Witness.plus_nil
#print axioms Witness.soc_nil
#print axioms Witness.plus_soc
#print axioms Witness.top_soc
#print axioms Witness.aug_const
#print axioms Witness.aug_nil
#print axioms Witness.aug_soc
#print axioms Witness.prod_formula
#print axioms Witness.prod_sq
#print axioms Witness.Rel
#print axioms Witness.Homology
#print axioms Witness.plusM
#print axioms Witness.opM
#print axioms Witness.op_formula
#print axioms Witness.op_sq
#print axioms Witness.project
#print axioms Witness.project_zero
#print axioms Witness.project_onto
#print axioms Witness.soc_cycle
#print axioms Witness.includeSoc
#print axioms Witness.recover
#print axioms Witness.include_injective
#print axioms Witness.include_zero
