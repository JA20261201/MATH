import Std

/-!
# Additive elimination on a finite Arf overring tree

A node has residue degree f, weighted multiplicity n (valuations count), and a
valuation profile e on the ambient branch set. In the numerical
reduction, a free-source surplus of c contributes c copies of (n-f,0);
a free-target surplus of q contributes q copies of (f,e). The remaining
data come from the children. Direct sums add costs and profiles.
Nodes store the nonnegative gap n-f (rather than an unrestricted n),
so n=f+gap by construction.

This file proves that the inductive reduction/assembly grammar and the
additive closure of all individual node generators coincide, at
arbitrary finite tree depth. It also verifies the signed raw-cost
bookkeeping for source surplus and target stripping. Actual Arf-ring
lattice decomposition, local algebraic witnesses, residue/valuation
identities, and globalization of sheaves are mathematical inputs,
not formalized here.
-/
namespace TreeElimination

structure Datum (I : Type) where
  cost : Nat
  profile : I → Nat

namespace Datum
variable {I : Type}

def zero : Datum I := ⟨0, fun _ => 0⟩

def add (a b : Datum I) : Datum I :=
  ⟨a.cost + b.cost, fun i => a.profile i + b.profile i⟩

def scale (q : Nat) (a : Datum I) : Datum I :=
  ⟨q * a.cost, fun i => q * a.profile i⟩

theorem add_assoc (a b c : Datum I) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c
  simp [add, Nat.add_assoc]

theorem add_comm (a b : Datum I) : add a b = add b a := by
  cases a; cases b
  simp [add, Nat.add_comm]

theorem add_reorder (a b c d : Datum I) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  cases a; cases b; cases c; cases d
  simp [add, Nat.add_left_comm, Nat.add_comm]

theorem zero_add (a : Datum I) : add zero a = a := by
  cases a
  simp [zero, add]

theorem add_zero (a : Datum I) : add a zero = a := by
  cases a
  simp [zero, add]

theorem scale_zero (a : Datum I) : scale 0 a = zero := by
  cases a
  simp [scale, zero]

theorem scale_one (a : Datum I) : scale 1 a = a := by
  cases a
  simp [scale]

theorem scale_succ (q : Nat) (a : Datum I) :
    scale (q + 1) a = add a (scale q a) := by
  cases a
  simp [scale, add, Nat.succ_mul, Nat.add_comm]

end Datum

def sourceGen {I : Type} (n f : Nat) : Datum I :=
  ⟨n - f, fun _ => 0⟩

def targetGen {I : Type} (f : Nat) (e : I → Nat) : Datum I :=
  ⟨f, e⟩

/- A finite tree and its list of children, as mutually recursive data.
The profile of each node is on the SAME branch index type, with zeros
outside its descendants. Thus child profiles add componentwise. -/
mutual
inductive Tree (I : Type) where
  | node (gap f : Nat) (e : I → Nat) (children : Forest I) : Tree I
inductive Forest (I : Type) where
  | nil : Forest I
  | cons (head : Tree I) (tail : Forest I) : Forest I
end

mutual
def treeGenerators {I : Type} : Tree I → List (Datum I)
  | .node gap f e children => sourceGen (f + gap) f :: targetGen f e :: forestGenerators children
def forestGenerators {I : Type} : Forest I → List (Datum I)
  | .nil => []
  | .cons t ts => treeGenerators t ++ forestGenerators ts
end

/-- Independent finite-sum grammar for the additive closure of a list. -/
inductive Closure {I : Type} (gs : List (Datum I)) : Datum I → Prop where
  | zero : Closure gs Datum.zero
  | generator {g : Datum I} : g ∈ gs → Closure gs g
  | add {a b : Datum I} : Closure gs a → Closure gs b → Closure gs (Datum.add a b)

theorem closure_mono {I : Type} {gs hs : List (Datum I)}
    {x : Datum I} (inc : ∀ g, g ∈ gs → g ∈ hs) (h : Closure gs x) :
    Closure hs x := by
  induction h with
  | zero => exact Closure.zero
  | generator h => exact Closure.generator (inc _ h)
  | add h1 h2 ih1 ih2 => exact Closure.add ih1 ih2

theorem closure_scale {I : Type} {gs : List (Datum I)} {x : Datum I}
    (h : Closure gs x) (q : Nat) : Closure gs (Datum.scale q x) := by
  induction q with
  | zero => rw [Datum.scale_zero]; exact Closure.zero
  | succ q ih => rw [Datum.scale_succ]; exact Closure.add h ih

theorem closure_append {I : Type} {gs hs : List (Datum I)} {a b : Datum I}
    (ha : Closure gs a) (hb : Closure hs b) :
    Closure (gs ++ hs) (Datum.add a b) := by
  apply Closure.add
  · exact closure_mono (fun g hg => List.mem_append.mpr (Or.inl hg)) ha
  · exact closure_mono (fun g hg => List.mem_append.mpr (Or.inr hg)) hb

/- The reduction grammar is different from the flattened generator list.
At a node, the free-source or free-target surplus is stripped first;
the remaining datum is assembled from its children. Direct sums may
combine different reductions, including opposite surplus signs. -/
mutual
inductive Attained {I : Type} : Tree I → Datum I → Prop where
  | zero (t : Tree I) : Attained t Datum.zero
  | source {gap f : Nat} {e : I → Nat} {kids : Forest I} {x : Datum I}
      (c : Nat) : ForestAttained kids x →
      Attained (.node gap f e kids) (Datum.add (Datum.scale c (sourceGen (f + gap) f)) x)
  | target {gap f : Nat} {e : I → Nat} {kids : Forest I} {x : Datum I}
      (q : Nat) : ForestAttained kids x →
      Attained (.node gap f e kids) (Datum.add (Datum.scale q (targetGen f e)) x)
  | sum {t : Tree I} {x y : Datum I} :
      Attained t x → Attained t y → Attained t (Datum.add x y)
inductive ForestAttained {I : Type} : Forest I → Datum I → Prop where
  | zero (ts : Forest I) : ForestAttained ts Datum.zero
  | cons {t : Tree I} {ts : Forest I} {x y : Datum I} :
      Attained t x → ForestAttained ts y → ForestAttained (.cons t ts) (Datum.add x y)
  | sum {ts : Forest I} {x y : Datum I} :
      ForestAttained ts x → ForestAttained ts y → ForestAttained ts (Datum.add x y)
end

-- Every reduction yields a sum of node generators.
theorem source_closure {I : Type} {gap f : Nat} {e : I → Nat}
    {kids : Forest I} {x : Datum I} (c : Nat)
    (hc : Closure (forestGenerators kids) x) :
    Closure (treeGenerators (.node gap f e kids))
      (Datum.add (Datum.scale c (sourceGen (f + gap) f)) x) := by
  apply Closure.add
  · apply closure_scale (q := c)
    exact Closure.generator (by simp [treeGenerators])
  · apply closure_mono _ hc
    intro g hg
    simp [treeGenerators, hg]

theorem target_closure {I : Type} {gap f : Nat} {e : I → Nat}
    {kids : Forest I} {x : Datum I} (q : Nat)
    (hc : Closure (forestGenerators kids) x) :
    Closure (treeGenerators (.node gap f e kids))
      (Datum.add (Datum.scale q (targetGen f e)) x) := by
  apply Closure.add
  · apply closure_scale (q := q)
    exact Closure.generator (by simp [treeGenerators])
  · apply closure_mono _ hc
    intro g hg
    simp [treeGenerators, hg]

theorem attained_to_closure {I : Type} {t : Tree I} {x : Datum I}
    (h : Attained t x) : Closure (treeGenerators t) x :=
  Attained.rec
    (motive_1 := fun t x _ => Closure (treeGenerators t) x)
    (motive_2 := fun ts x _ => Closure (forestGenerators ts) x)
    (fun _ => Closure.zero)
    (fun c _ ih => source_closure c ih)
    (fun q _ ih => target_closure q ih)
    (fun _ _ ih1 ih2 => Closure.add ih1 ih2)
    (fun _ => Closure.zero)
    (fun _ _ ih1 ih2 => closure_append ih1 ih2)
    (fun _ _ ih1 ih2 => Closure.add ih1 ih2)
    h

theorem forestAttained_to_closure {I : Type} {ts : Forest I} {x : Datum I}
    (h : ForestAttained ts x) : Closure (forestGenerators ts) x :=
  ForestAttained.rec
    (motive_1 := fun t x _ => Closure (treeGenerators t) x)
    (motive_2 := fun ts x _ => Closure (forestGenerators ts) x)
    (fun _ => Closure.zero)
    (fun c _ ih => source_closure c ih)
    (fun q _ ih => target_closure q ih)
    (fun _ _ ih1 ih2 => Closure.add ih1 ih2)
    (fun _ => Closure.zero)
    (fun _ _ ih1 ih2 => closure_append ih1 ih2)
    (fun _ _ ih1 ih2 => Closure.add ih1 ih2)
    h

-- Every individual generator can be assembled in the tree: use its
-- local witness, and pad every other node/branch by the zero datum.
mutual
theorem tree_generator_attained {I : Type} (t : Tree I) (g : Datum I)
    (hg : g ∈ treeGenerators t) : Attained t g := by
  cases t with
  | node gap f e kids =>
    change g ∈ sourceGen (f + gap) f :: targetGen f e :: forestGenerators kids at hg
    rcases List.mem_cons.mp hg with h | h
    · subst g
      have hw := Attained.source (gap := gap) (f := f) (e := e)
        (kids := kids) 1 (ForestAttained.zero kids)
      simpa [Datum.scale_one, Datum.add_zero] using hw
    · rcases List.mem_cons.mp h with h | h
      · subst g
        have hw := Attained.target (gap := gap) (f := f) (e := e)
          (kids := kids) 1 (ForestAttained.zero kids)
        simpa [Datum.scale_one, Datum.add_zero] using hw
      · have hw := Attained.source (gap := gap) (f := f) (e := e)
          (kids := kids) 0 (forest_generator_attained kids g h)
        simpa [Datum.scale_zero, Datum.zero_add] using hw
termination_by structural t

theorem forest_generator_attained {I : Type} (ts : Forest I) (g : Datum I)
    (hg : g ∈ forestGenerators ts) : ForestAttained ts g := by
  cases ts with
  | nil => simp [forestGenerators] at hg
  | cons t ts =>
    change g ∈ treeGenerators t ++ forestGenerators ts at hg
    rcases List.mem_append.mp hg with h | h
    · have hw := ForestAttained.cons (tree_generator_attained t g h) (ForestAttained.zero ts)
      simpa [Datum.add_zero] using hw
    · have hw := ForestAttained.cons (Attained.zero t) (forest_generator_attained ts g h)
      simpa [Datum.zero_add] using hw
termination_by structural ts
end

-- A finite sum of the individually realizable witnesses is realizable
-- by direct sums, with no restriction on the depth or number of nodes.
theorem closure_to_attained {I : Type} {t : Tree I} {x : Datum I}
    (h : Closure (treeGenerators t) x) : Attained t x := by
  induction h with
  | zero => exact Attained.zero t
  | generator hg => exact tree_generator_attained t _ hg
  | add ha hb ih1 ih2 => exact Attained.sum ih1 ih2

theorem forestClosure_to_attained {I : Type} {ts : Forest I} {x : Datum I}
    (h : Closure (forestGenerators ts) x) : ForestAttained ts x := by
  induction h with
  | zero => exact ForestAttained.zero ts
  | generator hg => exact forest_generator_attained ts _ hg
  | add ha hb ih1 ih2 => exact ForestAttained.sum ih1 ih2

/-- Universal semigroup characterization of the reduction grammar. -/
theorem attained_iff_generator_closure {I : Type} (t : Tree I) (x : Datum I) :
    Attained t x ↔ Closure (treeGenerators t) x :=
  ⟨attained_to_closure, closure_to_attained⟩

theorem forest_attained_iff_generator_closure {I : Type} (ts : Forest I) (x : Datum I) :
    ForestAttained ts x ↔ Closure (forestGenerators ts) x :=
  ⟨forestAttained_to_closure, forestClosure_to_attained⟩

/-! Signed cost elimination. The two identities below are arithmetic
consequences of the raw length identity, not new ring-theoretic claims. -/

/-- If cP ≥ cQ, the signed free-rank term is the nonnegative source
surplus cost (cP-cQ)*(n-f). -/
theorem source_surplus_cost (n f cP cQ rawChild d : Nat)
    (h : cQ ≤ cP)
    (raw : (d : Int) = ((n - f : Nat) : Int) * ((cP : Int) - (cQ : Int)) +
      (rawChild : Int)) :
    d = (cP - cQ) * (n - f) + rawChild := by
  have hs : (↑(cP - cQ) : Int) = (cP : Int) - (cQ : Int) := by omega
  rw [← hs, Int.mul_comm ((n - f : Nat) : Int) ((cP - cQ : Nat) : Int)] at raw
  omega

/-- If cQ ≥ cP, stripping q=cQ-cP target free summands leaves child
cost rest, with rawChild = rest + q*n. The negative signed contribution
then cancels exactly q*(n-f), leaving q*f + rest, not a negative cost. -/
theorem target_strip_cost (n f cP cQ rawChild rest d : Nat)
    (hf : f ≤ n) (hc : cP ≤ cQ)
    (raw : (d : Int) = ((n - f : Nat) : Int) * ((cP : Int) - (cQ : Int)) +
      (rawChild : Int))
    (strip : rawChild = rest + (cQ - cP) * n) :
    d = (cQ - cP) * f + rest := by
  let q : Nat := cQ - cP
  have hq : (cP : Int) - (cQ : Int) = -(q : Int) := by
    dsimp [q]
    omega
  have hn : (↑(n - f) : Int) = (n : Int) - (f : Int) := by omega
  have hr : (rawChild : Int) = (rest : Int) + (q : Int) * (n : Int) := by
    change rawChild = rest + q * n at strip
    rw [strip]
    simp
  have hcalc : ((n : Int) - (f : Int)) * (-(q : Int)) +
      ((rest : Int) + (q : Int) * (n : Int)) =
      (q : Int) * (f : Int) + (rest : Int) := by
    rw [Int.mul_neg, Int.sub_mul]
    rw [Int.mul_comm (n : Int) (q : Int), Int.mul_comm (f : Int) (q : Int)]
    omega
  rw [hn, hq, hr, hcalc] at raw
  change d = q * f + rest
  omega

/-- Incorporate an actual signed source surplus into the reduction
grammar, once the child datum has been obtained recursively. -/
theorem source_step_from_raw {I : Type} (gap f cP cQ rawChild d : Nat)
    (e : I → Nat) (kids : Forest I) (profile : I → Nat)
    (hc : cQ ≤ cP)
    (raw : (d : Int) = ((f + gap - f : Nat) : Int) * ((cP : Int) - (cQ : Int)) +
      (rawChild : Int))
    (child : ForestAttained kids ⟨rawChild, profile⟩) :
    Attained (.node gap f e kids) ⟨d, profile⟩ := by
  have hw := Attained.source (gap := gap) (f := f) (e := e) (cP - cQ) child
  have hd := source_surplus_cost (f + gap) f cP cQ rawChild d hc raw
  simpa [Datum.add, Datum.scale, sourceGen, hd] using hw

/-- Incorporate a stripped target surplus; the valuation vector q*e
is retained and the child profile is then added. -/
theorem target_step_from_raw {I : Type} (gap f cP cQ rawChild rest d : Nat)
    (e : I → Nat) (kids : Forest I) (profile : I → Nat)
    (hc : cP ≤ cQ)
    (raw : (d : Int) = ((f + gap - f : Nat) : Int) * ((cP : Int) - (cQ : Int)) +
      (rawChild : Int))
    (strip : rawChild = rest + (cQ - cP) * (f + gap))
    (child : ForestAttained kids ⟨rest, profile⟩) :
    Attained (.node gap f e kids)
      ⟨d, fun i => (cQ - cP) * e i + profile i⟩ := by
  have hw := Attained.target (gap := gap) (f := f) (e := e) (cQ - cP) child
  have hf : f ≤ f + gap := by omega
  have hd := target_strip_cost (f + gap) f cP cQ rawChild rest d hf hc raw strip
  simpa [Datum.add, Datum.scale, targetGen, hd] using hw

/-! A semantic bridge to local lattice realizations.
The following family predicate is arbitrary. The hypotheses are only
local algebraic facts: extraction of the signed raw length reduction and
availability of each local witness, plus direct sums and identities.
No equality with the global generator closure is assumed. -/

/-- Child realization data for an arbitrary semantic family predicate. -/
inductive FamilyForest {I : Type} (F : Tree I → Datum I → Prop) :
    Forest I → Datum I → Prop where
  | nil : FamilyForest F .nil Datum.zero
  | cons {t : Tree I} {ts : Forest I} {x y : Datum I} :
      F t x → FamilyForest F ts y → FamilyForest F (.cons t ts) (Datum.add x y)

/-- Local raw numerical identities supplied by lattice decomposition.
The target case includes the amount removed from the original child cost,
namely q*n, before the q*f local generator is counted.
Zero and sum are the identity/disjoint-direct-sum cases: a finite
direct sum of signed raw reductions is also a reduction. An actual
single-sign local reduction is just a special case of this grammar. -/
inductive RawReduction {I : Type} (F : Tree I → Datum I → Prop)
    (gap f : Nat) (e : I → Nat) (kids : Forest I) : Datum I → Prop where
  | zero : RawReduction F gap f e kids Datum.zero
  | source {cP cQ rawChild d : Nat} {profile : I → Nat}
      (hc : cQ ≤ cP)
      (raw : (d : Int) = ((f + gap - f : Nat) : Int) * ((cP : Int) - (cQ : Int)) +
        (rawChild : Int))
      (child : FamilyForest F kids ⟨rawChild, profile⟩) :
      RawReduction F gap f e kids ⟨d, profile⟩
  | target {cP cQ rawChild rest d : Nat} {profile : I → Nat}
      (hc : cP ≤ cQ)
      (raw : (d : Int) = ((f + gap - f : Nat) : Int) * ((cP : Int) - (cQ : Int)) +
        (rawChild : Int))
      (strip : rawChild = rest + (cQ - cP) * (f + gap))
      (child : FamilyForest F kids ⟨rest, profile⟩) :
      RawReduction F gap f e kids ⟨d, fun i => (cQ - cP) * e i + profile i⟩
  | sum {x y : Datum I} : RawReduction F gap f e kids x →
      RawReduction F gap f e kids y → RawReduction F gap f e kids (Datum.add x y)

structure FamilyLaws {I : Type} (F : Tree I → Datum I → Prop) where
  zero : ∀ t, F t Datum.zero
  sum : ∀ t x y, F t x → F t y → F t (Datum.add x y)
  reduce : ∀ gap f e kids x, F (.node gap f e kids) x → RawReduction F gap f e kids x
  sourceWitness : ∀ gap f e kids c x, FamilyForest F kids x →
    F (.node gap f e kids) (Datum.add (Datum.scale c (sourceGen (f + gap) f)) x)
  targetWitness : ∀ gap f e kids q x, FamilyForest F kids x →
    F (.node gap f e kids) (Datum.add (Datum.scale q (targetGen f e)) x)

theorem familyForest_zero_of {I : Type} {F : Tree I → Datum I → Prop}
    (hzero : ∀ t, F t Datum.zero) (ts : Forest I) : FamilyForest F ts Datum.zero := by
  cases ts with
  | nil => exact FamilyForest.nil
  | cons t ts =>
    have h := FamilyForest.cons (hzero t) (familyForest_zero_of hzero ts)
    simpa [Datum.zero_add] using h
termination_by structural ts

theorem familyForest_zero {I : Type} {F : Tree I → Datum I → Prop}
    (laws : FamilyLaws F) (ts : Forest I) : FamilyForest F ts Datum.zero :=
  familyForest_zero_of laws.zero ts

theorem familyForest_add {I : Type} {F : Tree I → Datum I → Prop}
    (hsum : ∀ t x y, F t x → F t y → F t (Datum.add x y))
    {ts : Forest I} {x y : Datum I}
    (ha : FamilyForest F ts x) (hb : FamilyForest F ts y) :
    FamilyForest F ts (Datum.add x y) := by
  induction ha generalizing y with
  | nil =>
    cases hb
    rw [Datum.zero_add]
    exact FamilyForest.nil
  | @cons t ts x1 x2 h1 h2 ih =>
    cases hb with
    | @cons _ _ y1 y2 h3 h4 =>
      rw [Datum.add_reorder]
      exact FamilyForest.cons (hsum t x1 y1 h1 h3) (ih h4)

-- Once children have been eliminated, any finite sum of local raw
-- reductions gives a reduction at the parent.
theorem raw_to_attained {I : Type} {F : Tree I → Datum I → Prop}
    {gap f : Nat} {e : I → Nat} {kids : Forest I} {x : Datum I}
    (translateChild : ∀ y, FamilyForest F kids y → ForestAttained kids y)
    (h : RawReduction F gap f e kids x) : Attained (.node gap f e kids) x := by
  induction h with
  | zero => exact Attained.zero _
  | @source cP cQ rawChild d profile hc raw child =>
    exact source_step_from_raw gap f cP cQ rawChild d e kids profile hc raw
      (translateChild _ child)
  | @target cP cQ rawChild rest d profile hc raw strip child =>
    exact target_step_from_raw gap f cP cQ rawChild rest d e kids profile hc raw strip
      (translateChild _ child)
  | sum ha hb ih1 ih2 => exact Attained.sum ih1 ih2

-- Every semantic realization reduces to the proven numerical grammar.
mutual
theorem family_to_attained {I : Type} {F : Tree I → Datum I → Prop}
    (laws : FamilyLaws F) (t : Tree I) (x : Datum I) (h : F t x) :
    Attained t x := by
  cases t with
  | node gap f e kids =>
    exact raw_to_attained (fun y hy => familyForest_to_attained laws kids y hy)
      (laws.reduce gap f e kids x h)
termination_by structural t

theorem familyForest_to_attained {I : Type} {F : Tree I → Datum I → Prop}
    (laws : FamilyLaws F) (ts : Forest I) (x : Datum I)
    (h : FamilyForest F ts x) : ForestAttained ts x := by
  cases ts with
  | nil =>
    cases h
    exact ForestAttained.zero _
  | cons t ts =>
    cases h with
    | cons ha hb =>
      exact ForestAttained.cons (family_to_attained laws t _ ha)
        (familyForest_to_attained laws ts _ hb)
termination_by structural ts
end

-- Conversely, the local witnesses realize any individual generator,
-- with identity data at all other children.
mutual
theorem tree_generator_family {I : Type} {F : Tree I → Datum I → Prop}
    (laws : FamilyLaws F) (t : Tree I) (g : Datum I)
    (hg : g ∈ treeGenerators t) : F t g := by
  cases t with
  | node gap f e kids =>
    change g ∈ sourceGen (f + gap) f :: targetGen f e :: forestGenerators kids at hg
    rcases List.mem_cons.mp hg with h | h
    · subst g
      have hw := laws.sourceWitness gap f e kids 1 Datum.zero (familyForest_zero laws kids)
      simpa [Datum.scale_one, Datum.add_zero] using hw
    · rcases List.mem_cons.mp h with h | h
      · subst g
        have hw := laws.targetWitness gap f e kids 1 Datum.zero (familyForest_zero laws kids)
        simpa [Datum.scale_one, Datum.add_zero] using hw
      · have hw := laws.sourceWitness gap f e kids 0 g (forest_generator_family laws kids g h)
        simpa [Datum.scale_zero, Datum.zero_add] using hw
termination_by structural t

theorem forest_generator_family {I : Type} {F : Tree I → Datum I → Prop}
    (laws : FamilyLaws F) (ts : Forest I) (g : Datum I)
    (hg : g ∈ forestGenerators ts) : FamilyForest F ts g := by
  cases ts with
  | nil => simp [forestGenerators] at hg
  | cons t ts =>
    change g ∈ treeGenerators t ++ forestGenerators ts at hg
    rcases List.mem_append.mp hg with h | h
    · have hw := FamilyForest.cons (tree_generator_family laws t g h) (familyForest_zero laws ts)
      simpa [Datum.add_zero] using hw
    · have hw := FamilyForest.cons (laws.zero t) (forest_generator_family laws ts g h)
      simpa [Datum.zero_add] using hw
termination_by structural ts
end

/-- Main conditional semigroup theorem for the actual family predicate:
the local raw length identities and witnesses imply the global
characterization, in both directions, for arbitrary finite trees. -/
theorem family_semigroup {I : Type} {F : Tree I → Datum I → Prop}
    (laws : FamilyLaws F) (t : Tree I) (x : Datum I) :
    F t x ↔ Closure (treeGenerators t) x := by
  constructor
  · intro h
    exact attained_to_closure (family_to_attained laws t x h)
  · intro h
    induction h with
    | zero => exact laws.zero t
    | generator hg => exact tree_generator_family laws t _ hg
    | add ha hb ih1 ih2 => exact laws.sum t _ _ ih1 ih2

/-! Nonvacuity: the numerical Attained predicate is a concrete
model of every FamilyLaws field, without assuming a FamilyLaws value.
The identity and direct-sum cases of RawReduction are essential for
this statement (a sum of opposite local surplus signs need not itself
be a single surplus step in an arbitrary numerical tree). -/

theorem canonical_raw_source {I : Type} {F : Tree I → Datum I → Prop}
    {gap f : Nat} {e : I → Nat} {kids : Forest I} {x : Datum I} (c : Nat)
    (child : FamilyForest F kids x) :
    RawReduction F gap f e kids (Datum.add (Datum.scale c (sourceGen (f + gap) f)) x) := by
  cases x with
  | mk d profile =>
    have hr : (↑(c * (f + gap - f) + d) : Int) =
        ((f + gap - f : Nat) : Int) * ((c : Int) - (0 : Int)) + (d : Int) := by
      simp [Int.mul_comm]
    have h := RawReduction.source (F := F) (gap := gap) (f := f) (e := e)
      (kids := kids) (cP := c) (cQ := 0) (by omega) hr child
    simpa [Datum.add, Datum.scale, sourceGen] using h

theorem canonical_raw_target {I : Type} {F : Tree I → Datum I → Prop}
    {gap f : Nat} {e : I → Nat} {kids : Forest I} {x : Datum I} (q : Nat)
    (child : FamilyForest F kids x) :
    RawReduction F gap f e kids (Datum.add (Datum.scale q (targetGen f e)) x) := by
  cases x with
  | mk d profile =>
    have hs : f + gap - f = gap := by omega
    have hr : (↑(q * f + d) : Int) =
        ((f + gap - f : Nat) : Int) * ((0 : Int) - (q : Int)) +
          (↑(d + q * (f + gap)) : Int) := by
      rw [hs]
      simp [Int.mul_comm]
      rw [Int.add_mul, Int.mul_neg]
      omega
    have h := RawReduction.target (F := F) (gap := gap) (f := f) (e := e)
      (kids := kids) (cP := 0) (cQ := q) (rest := d)
      (by omega) hr (by simp) child
    simpa [Datum.add, Datum.scale, targetGen] using h

def RawOfTree {I : Type} (F : Tree I → Datum I → Prop) (t : Tree I)
    (x : Datum I) : Prop :=
  match t with
  | .node gap f e kids => RawReduction F gap f e kids x

theorem attained_raw {I : Type} {t : Tree I} {x : Datum I}
    (h : Attained t x) : RawOfTree Attained t x :=
  Attained.rec
    (motive_1 := fun t x _ => RawOfTree Attained t x)
    (motive_2 := fun ts x _ => FamilyForest Attained ts x)
    (fun t => by cases t; exact RawReduction.zero)
    (fun c _ ih => canonical_raw_source c ih)
    (fun q _ ih => canonical_raw_target q ih)
    (fun {t} {x} {y} ha hb ih1 ih2 => by cases t; exact RawReduction.sum ih1 ih2)
    (fun ts => familyForest_zero_of Attained.zero ts)
    (fun ha _ _ ih2 => FamilyForest.cons ha ih2)
    (fun _ _ ih1 ih2 => familyForest_add (fun _ _ _ => Attained.sum) ih1 ih2)
    h

theorem familyForest_attained {I : Type} {ts : Forest I} {x : Datum I}
    (h : FamilyForest (@Attained I) ts x) : ForestAttained ts x := by
  induction h with
  | nil => exact ForestAttained.zero _
  | cons ha hb ih => exact ForestAttained.cons ha ih

/-- An explicit model proving the abstract local laws are consistent.
This constructs every field for numerical Attained. -/
theorem numerical_family_laws (I : Type) : FamilyLaws (@Attained I) where
  zero := Attained.zero
  sum := fun _ _ _ => Attained.sum
  reduce := fun _ _ _ _ _ h => attained_raw h
  sourceWitness := fun _ _ _ _ c _ h => Attained.source c (familyForest_attained h)
  targetWitness := fun _ _ _ _ q _ h => Attained.target q (familyForest_attained h)

/-! Fixed-tree variant. A single actual Arf overring tree need not
define a family predicate satisfying laws on every abstract tree.
Only provide laws at its own nodes, together with the recursively
specified child-node laws. This is sufficient for the same conclusion. -/

structure NodeLaws {I : Type} (F : Tree I → Datum I → Prop)
    (gap f : Nat) (e : I → Nat) (kids : Forest I) where
  zero : F (.node gap f e kids) Datum.zero
  sum : ∀ x y, F (.node gap f e kids) x → F (.node gap f e kids) y →
    F (.node gap f e kids) (Datum.add x y)
  reduce : ∀ x, F (.node gap f e kids) x → RawReduction F gap f e kids x
  sourceWitness : ∀ c x, FamilyForest F kids x →
    F (.node gap f e kids) (Datum.add (Datum.scale c (sourceGen (f + gap) f)) x)
  targetWitness : ∀ q x, FamilyForest F kids x →
    F (.node gap f e kids) (Datum.add (Datum.scale q (targetGen f e)) x)

mutual
inductive TreeLaws {I : Type} (F : Tree I → Datum I → Prop) : Tree I → Prop where
  | node {gap f : Nat} {e : I → Nat} {kids : Forest I} :
      NodeLaws F gap f e kids → ForestLaws F kids → TreeLaws F (.node gap f e kids)
inductive ForestLaws {I : Type} (F : Tree I → Datum I → Prop) : Forest I → Prop where
  | nil : ForestLaws F .nil
  | cons {t : Tree I} {ts : Forest I} :
      TreeLaws F t → ForestLaws F ts → ForestLaws F (.cons t ts)
end

theorem treeLaws_zero {I : Type} {F : Tree I → Datum I → Prop}
    {t : Tree I} (laws : TreeLaws F t) : F t Datum.zero := by
  cases laws with
  | node hn hk => exact hn.zero

theorem treeLaws_sum {I : Type} {F : Tree I → Datum I → Prop}
    {t : Tree I} (laws : TreeLaws F t) {x y : Datum I} (hx : F t x) (hy : F t y) :
    F t (Datum.add x y) := by
  cases laws with
  | node hn hk => exact hn.sum x y hx hy

theorem local_familyForest_zero {I : Type} {F : Tree I → Datum I → Prop}
    {ts : Forest I} (laws : ForestLaws F ts) : FamilyForest F ts Datum.zero := by
  cases ts with
  | nil => exact FamilyForest.nil
  | cons t ts =>
    cases laws with
    | cons ht hs =>
      have h := FamilyForest.cons (treeLaws_zero ht) (local_familyForest_zero hs)
      simpa [Datum.zero_add] using h
termination_by structural ts

mutual
theorem local_family_to_attained {I : Type} {F : Tree I → Datum I → Prop}
    (t : Tree I) (laws : TreeLaws F t) (x : Datum I) (h : F t x) :
    Attained t x := by
  cases t with
  | node gap f e kids =>
    cases laws with
    | node hn hk =>
      exact raw_to_attained (fun y hy => local_forest_to_attained kids hk y hy)
        (hn.reduce x h)
termination_by structural t

theorem local_forest_to_attained {I : Type} {F : Tree I → Datum I → Prop}
    (ts : Forest I) (laws : ForestLaws F ts) (x : Datum I)
    (h : FamilyForest F ts x) : ForestAttained ts x := by
  cases ts with
  | nil =>
    cases h
    exact ForestAttained.zero _
  | cons t ts =>
    cases laws with
    | cons ht hs =>
      cases h with
      | cons ha hb =>
        exact ForestAttained.cons (local_family_to_attained t ht _ ha)
          (local_forest_to_attained ts hs _ hb)
termination_by structural ts
end

mutual
theorem local_tree_generator_family {I : Type} {F : Tree I → Datum I → Prop}
    (t : Tree I) (laws : TreeLaws F t) (g : Datum I)
    (hg : g ∈ treeGenerators t) : F t g := by
  cases t with
  | node gap f e kids =>
    cases laws with
    | node hn hk =>
      change g ∈ sourceGen (f + gap) f :: targetGen f e :: forestGenerators kids at hg
      rcases List.mem_cons.mp hg with h | h
      · subst g
        have hw := hn.sourceWitness 1 Datum.zero (local_familyForest_zero hk)
        simpa [Datum.scale_one, Datum.add_zero] using hw
      · rcases List.mem_cons.mp h with h | h
        · subst g
          have hw := hn.targetWitness 1 Datum.zero (local_familyForest_zero hk)
          simpa [Datum.scale_one, Datum.add_zero] using hw
        · have hw := hn.sourceWitness 0 g (local_forest_generator_family kids hk g h)
          simpa [Datum.scale_zero, Datum.zero_add] using hw
termination_by structural t

theorem local_forest_generator_family {I : Type} {F : Tree I → Datum I → Prop}
    (ts : Forest I) (laws : ForestLaws F ts) (g : Datum I)
    (hg : g ∈ forestGenerators ts) : FamilyForest F ts g := by
  cases ts with
  | nil => simp [forestGenerators] at hg
  | cons t ts =>
    cases laws with
    | cons ht hs =>
      change g ∈ treeGenerators t ++ forestGenerators ts at hg
      rcases List.mem_append.mp hg with h | h
      · have hw := FamilyForest.cons (local_tree_generator_family t ht g h)
          (local_familyForest_zero hs)
        simpa [Datum.add_zero] using hw
      · have hw := FamilyForest.cons (treeLaws_zero ht)
          (local_forest_generator_family ts hs g h)
        simpa [Datum.zero_add] using hw
termination_by structural ts
end

/-- Main fixed-tree theorem. The assumptions refer only to this tree
and its recursively listed descendants, not to unrelated trees. -/
theorem fixed_tree_family_semigroup {I : Type} {F : Tree I → Datum I → Prop}
    (t : Tree I) (laws : TreeLaws F t) (x : Datum I) :
    F t x ↔ Closure (treeGenerators t) x := by
  constructor
  · intro h
    exact attained_to_closure (local_family_to_attained t laws x h)
  · intro h
    induction h with
    | zero => exact treeLaws_zero laws
    | generator hg => exact local_tree_generator_family t laws _ hg
    | add ha hb ih1 ih2 => exact treeLaws_sum laws ih1 ih2

-- A universal model restricts to a model at any given tree.
mutual
theorem restrict_tree_laws {I : Type} {F : Tree I → Datum I → Prop}
    (laws : FamilyLaws F) (t : Tree I) : TreeLaws F t := by
  cases t with
  | node gap f e kids =>
    exact TreeLaws.node
      ⟨laws.zero _, laws.sum _, laws.reduce gap f e kids,
       laws.sourceWitness gap f e kids, laws.targetWitness gap f e kids⟩
      (restrict_forest_laws laws kids)
termination_by structural t

theorem restrict_forest_laws {I : Type} {F : Tree I → Datum I → Prop}
    (laws : FamilyLaws F) (ts : Forest I) : ForestLaws F ts := by
  cases ts with
  | nil => exact ForestLaws.nil
  | cons t ts => exact ForestLaws.cons (restrict_tree_laws laws t) (restrict_forest_laws laws ts)
termination_by structural ts
end

/-- Nonvacuity on every fixed finite tree, in particular on leaves. -/
theorem numerical_fixed_tree_laws {I : Type} (t : Tree I) :
    TreeLaws Attained t := restrict_tree_laws (numerical_family_laws I) t

#print axioms closure_scale
#print axioms attained_to_closure
#print axioms tree_generator_attained
#print axioms closure_to_attained
#print axioms attained_iff_generator_closure
#print axioms forest_attained_iff_generator_closure
#print axioms source_surplus_cost
#print axioms target_strip_cost
#print axioms source_step_from_raw
#print axioms target_step_from_raw
#print axioms family_to_attained
#print axioms tree_generator_family
#print axioms family_semigroup
#print axioms attained_raw
#print axioms numerical_family_laws
#print axioms fixed_tree_family_semigroup
#print axioms numerical_fixed_tree_laws

end TreeElimination
