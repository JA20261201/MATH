import Std

/-!
The independent-lift step in the dimension charge for a minimal nonface.
Each coordinate block has locally independent vectors in the quotient.
Lift them to their own blocks. Coordinate projections, which kill every
other block, prove independence of the entire rectangular family.

Std has no full Mathlib finite-dimensional vector-space hierarchy;
ordinary finite-sum and scalar laws, and the usual dimension cardinality
and rank-nullity bounds, are explicit interfaces. No independence of
the combined family or cost inequality is assumed. Local dimension
estimates from the geometric witnesses are separate inputs.
-/
namespace UnitCost

structure LinearData (F X : Type) where
  zero : X
  add : X → X → X
  smul : F → X → X
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  smul_zero : ∀ a, smul a zero = zero

namespace LinearData
variable {F X : Type} (L : LinearData F X)
theorem zero_add (x : X) : L.add L.zero x = x := by rw [L.add_comm,L.add_zero]

/-- A finite sum in the chosen additive space. -/
def sumFin : (n : Nat) → (Fin n → X) → X
  | 0, _ => L.zero
  | n+1, f => L.add (f 0) (sumFin n (fun i => f i.succ))

theorem sumFin_congr (n : Nat) (f g : Fin n → X) (h : ∀ i, f i=g i) :
    L.sumFin n f = L.sumFin n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change L.add (f 0) (L.sumFin n (fun i => f i.succ)) =
      L.add (g 0) (L.sumFin n (fun i => g i.succ))
    rw [h 0, ih _ _ (fun i => h i.succ)]

theorem sumFin_zero (n : Nat) (f : Fin n → X) (h : ∀ i, f i=L.zero) :
    L.sumFin n f=L.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change L.add (f 0) (L.sumFin n (fun i => f i.succ)) = L.zero
    rw [h 0,ih _ (fun i => h i.succ),L.add_zero]

theorem sumFin_delta (n : Nat) (i : Fin n) (x : X) :
    L.sumFin n (fun j => if j=i then x else L.zero)=x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · change L.add (if (0 : Fin (n+1))=0 then x else L.zero)
        (L.sumFin n (fun j => if j.succ=0 then x else L.zero)) = x
      simp only [ite_true,Fin.succ_ne_zero,ite_false]
      rw [L.sumFin_zero _ _ (fun _ => rfl),L.add_zero]
    · change L.add (if (0:Fin (n+1))=i.succ then x else L.zero)
        (L.sumFin n (fun j => if j.succ=i.succ then x else L.zero)) = x
      simp only [Ne.symm (Fin.succ_ne_zero i),ite_false,Fin.succ_inj,L.zero_add]
      exact ih i

def combination (n : Nat) (v : Fin n → X) (a : Fin n → F) : X :=
  L.sumFin n (fun i => L.smul (a i) (v i))

def Independent (zeroF : F) (n : Nat) (v : Fin n → X) : Prop :=
  ∀ a : Fin n → F, L.combination n v a=L.zero → ∀ i, a i=zeroF

/-- The combination over a rectangular family is a sum of the combinations
over its rows. Its coefficient domain has exactly m*k entries. -/
def gridCombination (m k : Nat) (v : Fin m → Fin k → X)
    (a : Fin m → Fin k → F) : X :=
  L.sumFin m (fun j => L.combination k (v j) (a j))

def GridIndependent (zeroF : F) (m k : Nat) (v : Fin m → Fin k → X) : Prop :=
  ∀ a : Fin m → Fin k → F, L.gridCombination m k v a=L.zero →
    ∀ j i, a j i=zeroF

end LinearData

structure LinearMapData {F X Y : Type} (L : LinearData F X) (M : LinearData F Y) where
  f : X → Y
  map_zero : f L.zero = M.zero
  map_add : ∀ a b, f (L.add a b) = M.add (f a) (f b)
  map_smul : ∀ a x, f (L.smul a x) = M.smul a (f x)

namespace LinearMapData
variable {F X Y : Type} {L : LinearData F X} {M : LinearData F Y}
    (P : LinearMapData L M)
theorem map_sumFin (n : Nat) (v : Fin n → X) :
    P.f (L.sumFin n v) = M.sumFin n (fun i => P.f (v i)) := by
  induction n with
  | zero => exact P.map_zero
  | succ n ih =>
    change P.f (L.add (v 0) (L.sumFin n (fun i => v i.succ))) =
      M.add (P.f (v 0)) (M.sumFin n (fun i => P.f (v i.succ)))
    rw [P.map_add,ih]

theorem map_combination (n : Nat) (v : Fin n → X) (a : Fin n → F) :
    P.f (L.combination n v a) = M.combination n (fun i => P.f (v i)) a := by
  unfold LinearData.combination
  rw [P.map_sumFin]
  exact M.sumFin_congr _ _ _ (fun i => P.map_smul _ _)

/-- Linear images independent imply the original vectors independent. -/
theorem lift_independent (zeroF : F) (n : Nat) (v : Fin n → X)
    (h : M.Independent zeroF n (fun i => P.f (v i))) :
    L.Independent zeroF n v := by
  intro a ha
  have hh := congrArg P.f ha
  rw [P.map_combination,P.map_zero] at hh
  exact h a hh

theorem map_gridCombination (m k : Nat) (v : Fin m → Fin k → X)
    (a : Fin m → Fin k → F) :
    P.f (L.gridCombination m k v a) =
      M.gridCombination m k (fun j i => P.f (v j i)) a := by
  unfold LinearData.gridCombination
  rw [P.map_sumFin]
  exact M.sumFin_congr _ _ _ (fun j => P.map_combination _ _ _)
end LinearMapData

variable {F X Y : Type} (L : LinearData F X) (M : LinearData F Y)
    (zeroF : F)

/-- Applying coordinate projection j to a global relation leaves exactly
its own block combination: every other block is killed term by term. -/
theorem projection_isolates (m k : Nat) (v : Fin m → Fin k → X)
    (a : Fin m → Fin k → F) (proj : Fin m → LinearMapData L L)
    (fixed : ∀ j i, (proj j).f (v j i)=v j i)
    (killed : ∀ j l, j≠l → ∀ i, (proj j).f (v l i)=L.zero)
    (j : Fin m) :
    (proj j).f (L.gridCombination m k v a) = L.combination k (v j) (a j) := by
  rw [(proj j).map_gridCombination]
  unfold LinearData.gridCombination
  have h : ∀ l : Fin m,
      L.combination k (fun i => (proj j).f (v l i)) (a l) =
        if l=j then L.combination k (v j) (a j) else L.zero := by
    intro l
    by_cases he : l=j
    · subst l
      simp only [ite_true,LinearData.combination]
      exact L.sumFin_congr _ _ _ (fun i => congrArg (L.smul (a j i)) (fixed j i))
    · rw [ite_eq_right he]
      unfold LinearData.combination
      apply L.sumFin_zero
      intro i
      change L.smul (a l i) ((proj j).f (v l i))=L.zero
      rw [killed j l (Ne.symm he) i,L.smul_zero]
  rw [L.sumFin_congr _ _ _ h,L.sumFin_delta]

/-- Direct coordinate blocks preserve independence of the union, without
requiring independence of their images after taking the quotient. -/
theorem grid_independent_of_blocks (m k : Nat) (v : Fin m → Fin k → X)
    (proj : Fin m → LinearMapData L L)
    (fixed : ∀ j i, (proj j).f (v j i)=v j i)
    (killed : ∀ j l, j≠l → ∀ i, (proj j).f (v l i)=L.zero)
    (localInd : ∀ j, L.Independent zeroF k (v j)) :
    L.GridIndependent zeroF m k v := by
  intro a ha j i
  have h := congrArg (proj j).f ha
  rw [projection_isolates L m k v a proj fixed killed j,(proj j).map_zero] at h
  exact localInd j (a j) h i

/-- Local independent vectors lie in π(K_j), hence admit lifts. Their
lifts are in the preimage of the protected space V0. The theorem proves
global rectangular independence of some such choice of lifts. -/
theorem choose_independent_lifts (π : LinearMapData L M) (m k : Nat)
    (K : Fin m → X → Prop) (V0 : Y → Prop)
    (proj : Fin m → LinearMapData L L)
    (fixed : ∀ j x, K j x → (proj j).f x=x)
    (killed : ∀ j l, j≠l → ∀ x, K l x → (proj j).f x=L.zero)
    (w : Fin m → Fin k → Y)
    (localInd : ∀ j, M.Independent zeroF k (w j))
    (inV0 : ∀ j i, V0 (w j i))
    (inImage : ∀ j i, ∃ x, K j x ∧ π.f x=w j i) :
    ∃ v : Fin m → Fin k → X,
      (∀ j i, K j (v j i) ∧ π.f (v j i)=w j i ∧ V0 (π.f (v j i))) ∧
      L.GridIndependent zeroF m k v := by
  classical
  let v : Fin m → Fin k → X := fun j i => Classical.choose (inImage j i)
  have hv : ∀ j i, K j (v j i) ∧ π.f (v j i)=w j i :=
    fun j i => Classical.choose_spec (inImage j i)
  have hvind : ∀ j, L.Independent zeroF k (v j) := by
    intro j
    apply π.lift_independent
    have he : (fun i => π.f (v j i))=w j := funext (fun i => (hv j i).2)
    rw [he]
    exact localInd j
  refine ⟨v,?_,grid_independent_of_blocks L zeroF m k v proj
    (fun j i => fixed j (v j i) (hv j i).1)
    (fun j l h i => killed j l h (v l i) (hv l i).1) hvind⟩
  intro j i
  refine ⟨(hv j i).1,(hv j i).2,?_⟩
  rw [(hv j i).2]
  exact inV0 j i

/-- The external dimension inequality at a test: n−1 affine independent
witnesses, after an externally justified positive normalization, give
a difference span of dimension at least n−2, with at most one direction
surviving modulo the given block. These standard linear-algebra bounds
imply the required intersection dimension, with truncated subtraction. -/
theorem local_dimension_bound (n spanDim intersectionDim axisDim : Nat)
    (hspan : n-2 ≤ spanDim) (hquot : spanDim ≤ intersectionDim+axisDim)
    (haxes : axisDim ≤ 1) : n-3 ≤ intersectionDim := by
  omega

/-- Complete dimension charge. The generic cardinality interface for the
preimage of V0 bounds every independent rectangular family in it, not
only the particular lifts below. Its dimension is bounded independently
by rank-nullity. Combining those inputs with the proved direct-block
independence gives the exact requested bound. -/
theorem unit_cost_general (π : LinearMapData L M) (n k R kernelDim v0Dim preimageDim : Nat)
    (K : Fin (2*n) → X → Prop) (V0 : Y → Prop)
    (proj : Fin (2*n) → LinearMapData L L)
    (fixed : ∀ j x, K j x → (proj j).f x=x)
    (killed : ∀ j l, j≠l → ∀ x, K l x → (proj j).f x=L.zero)
    (w : Fin (2*n) → Fin k → Y)
    (localInd : ∀ j, M.Independent zeroF k (w j))
    (inV0 : ∀ j i, V0 (w j i))
    (inImage : ∀ j i, ∃ x, K j x ∧ π.f x=w j i)
    (dimension_cardinality : ∀ (m k : Nat) (v : Fin m → Fin k → X),
      (∀ j i, V0 (π.f (v j i))) → L.GridIndependent zeroF m k v →
      m*k ≤ preimageDim)
    (rank_nullity : preimageDim ≤ kernelDim+v0Dim)
    (kernel_bound : kernelDim ≤ R) (v0_bound : v0Dim ≤ n) :
    R+n ≥ 2*n*k := by
  obtain ⟨v,hv,hi⟩ := choose_independent_lifts L M zeroF π (2*n) k K V0 proj
    fixed killed w localInd inV0 inImage
  have hc := dimension_cardinality (2*n) k v (fun j i => (hv j i).2.2) hi
  exact Nat.le_trans hc (Nat.le_trans rank_nullity (Nat.add_le_add kernel_bound v0_bound))

/-- The improved geometric input provides n−3 lifts per block (the
positive normalization and affine-independence argument are external).
This specializes the general cost theorem without changing its proof. -/
theorem unit_cost (π : LinearMapData L M) (n R kernelDim v0Dim preimageDim : Nat)
    (K : Fin (2*n) → X → Prop) (V0 : Y → Prop)
    (proj : Fin (2*n) → LinearMapData L L)
    (fixed : ∀ j x, K j x → (proj j).f x=x)
    (killed : ∀ j l, j≠l → ∀ x, K l x → (proj j).f x=L.zero)
    (w : Fin (2*n) → Fin (n-3) → Y)
    (localInd : ∀ j, M.Independent zeroF (n-3) (w j))
    (inV0 : ∀ j i, V0 (w j i))
    (inImage : ∀ j i, ∃ x, K j x ∧ π.f x=w j i)
    (dimension_cardinality : ∀ (m k : Nat) (v : Fin m → Fin k → X),
      (∀ j i, V0 (π.f (v j i))) → L.GridIndependent zeroF m k v →
      m*k ≤ preimageDim)
    (rank_nullity : preimageDim ≤ kernelDim+v0Dim)
    (kernel_bound : kernelDim ≤ R) (v0_bound : v0Dim ≤ n) :
    R+n ≥ 2*n*(n-3) :=
  unit_cost_general L M zeroF π n (n-3) R kernelDim v0Dim preimageDim
    K V0 proj fixed killed w localInd inV0 inImage dimension_cardinality
    rank_nullity kernel_bound v0_bound

#print axioms UnitCost.LinearMapData.lift_independent
#print axioms UnitCost.projection_isolates
#print axioms UnitCost.grid_independent_of_blocks
#print axioms UnitCost.choose_independent_lifts
#print axioms UnitCost.local_dimension_bound
#print axioms UnitCost.unit_cost_general
#print axioms UnitCost.unit_cost

end UnitCost
