import Std

/-!
# Independent nilpotent chains from defect classes

Suppose the vectors T u_i = N v_i have independent cosets modulo
N(ker(T^(s-1))).  Then the vectors T^j v_i, 0 ≤ j < s, are
independent: a relation among the top vectors produces an element
of that kernel, and one peels the coefficients of lower powers by
successively applying powers of T.

When N u_i = 0 and T^2 = 0, independence of T u_i modulo N(ker T)
also gives the stronger independence of u_i, v_i, T u_i, T v_i.

Here the scalar operations and linear maps are explicit, and the
proof works over any module with the stated operations/laws.  No
finite dimension, cardinality calculation, cohomology identification,
or exact computation of a defect space is formalized.
-/
namespace Chains
universe k v i

structure Space (K : Type k) (V : Type v) where
  zeroK : K
  zero : V
  add : V → V → V
  smul : K → V → V
  addZero : ∀ x, add x zero=x
  zeroAdd : ∀ x, add zero x=x
  zeroSmul : ∀ x, smul zeroK x=zero

structure Linear {K : Type k} {V : Type v} (M : Space K V) where
  toFun : V → V
  mapZero : toFun M.zero=M.zero
  mapAdd : ∀ x y, toFun (M.add x y)=M.add (toFun x) (toFun y)
  mapSmul : ∀ a x, toFun (M.smul a x)=M.smul a (toFun x)

variable {K : Type k} {V : Type v} (M : Space K V)

/-- Sum over a specified index list, with no restriction on its length. -/
def combine {I : Type i} (a : I → K) (f : I → V) : List I → V
  | [] => M.zero
  | j::js => M.add (M.smul (a j) (f j)) (combine a f js)

theorem combineZero {I : Type i} (a : I → K) (f : I → V) (js : List I)
    (h : ∀ j, a j=M.zeroK) : combine M a f js=M.zero := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [combine,h j,M.zeroSmul,ih,M.zeroAdd]

theorem combineMap (F : Linear M) {I : Type i}
    (a : I → K) (f : I → V) (js : List I) :
    F.toFun (combine M a f js)=combine M a (fun j=>F.toFun (f j)) js := by
  induction js with
  | nil => exact F.mapZero
  | cons j js ih => simp only [combine,F.mapAdd,F.mapSmul,ih]

theorem combineCongr {I : Type i} (a : I → K) (f g : I → V) (js : List I)
    (h : ∀ j, f j=g j) :
    combine M a f js=combine M a g js := by
  rw [show f=g from funext h]

theorem combineZeroVec {I : Type i} (a : I → K) (F : Linear M) (f : I → V)
    (js : List I) (h : ∀ j, F.toFun (f j)=M.zero)
    (hsmul : ∀ c, M.smul c M.zero=M.zero) :
    F.toFun (combine M a f js)=M.zero := by
  rw [combineMap]
  induction js with
  | nil => rfl
  | cons j js ih => simp only [combine,h j,hsmul,ih,M.zeroAdd]

def power (F : Linear M) : Nat → V → V
  | 0, x => x
  | n+1, x => F.toFun (power F n x)

theorem powerZero (F : Linear M) (n : Nat) : power M F n M.zero=M.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power,ih,F.mapZero]

theorem powerAdd (F : Linear M) (n : Nat) (x y : V) :
    power M F n (M.add x y)=M.add (power M F n x) (power M F n y) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power,ih,F.mapAdd]

theorem powerSmul (F : Linear M) (n : Nat) (c : K) (x : V) :
    power M F n (M.smul c x)=M.smul c (power M F n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [power,ih,F.mapSmul]

def powerMap (F : Linear M) (n : Nat) : Linear M where
  toFun := power M F n
  mapZero := powerZero M F n
  mapAdd := powerAdd M F n
  mapSmul := powerSmul M F n

theorem powerComp (F : Linear M) (n t : Nat) (x : V) :
    power M F n (power M F t x)=power M F (n+t) x := by
  induction n with
  | zero => simp only [power,Nat.zero_add]
  | succ n ih =>
    simp only [power,ih,Nat.succ_add]

theorem powerStep (F : Linear M) (n : Nat) (x : V) :
    power M F n (F.toFun x)=power M F (n+1) x := by
  exact powerComp M F n 1 x

/-- Independent defect cosets: the linear combination of the T u_i
can lie in N(ker(T^d)) only if all coefficients are zero.  This is
an explicit independence premise about the defect, not about any
chain vectors. -/
def DefectIndependent {I : Type i} (N T : Linear M) (d : Nat)
    (js : List I) (u : I → V) : Prop :=
  ∀ (a : I → K) (w : V), power M T d w=M.zero →
    N.toFun w=combine M a (fun j=>T.toFun (u j)) js →
    ∀ j, a j=M.zeroK

/-- The top vectors of all chains are independent.  A linear
relation here gives a witness w in ker(T^d). -/
theorem topIndependent {I : Type i} (N T : Linear M) (d : Nat)
    (js : List I) (u v : I → V)
    (h : DefectIndependent M N T d js u)
    (hlink : ∀ j, N.toFun (v j)=T.toFun (u j))
    (a : I → K) (ha : power M T d (combine M a v js)=M.zero) :
    ∀ j, a j=M.zeroK := by
  apply h a (combine M a v js) ha
  rw [combineMap]
  exact combineCongr M a _ _ js hlink

/-- Horner form of the finite sum Σ T^j(w_j), j<d. -/
def chain (T : Linear M) (w : Nat → V) : Nat → V
  | 0 => M.zero
  | n+1 => M.add (w 0) (T.toFun (chain T (fun j=>w (j+1)) n))

/-- The equivalent expanded finite sum. -/
def expanded (T : Linear M) (w : Nat → V) (offset : Nat) : Nat → V
  | 0 => M.zero
  | n+1 => M.add (power M T offset (w 0))
      (expanded T (fun j=>w (j+1)) (offset+1) n)

theorem chainExpansion (T : Linear M) (w : Nat → V) (offset n : Nat) :
    power M T offset (chain M T w n)=expanded M T w offset n := by
  induction n generalizing w offset with
  | zero => exact powerZero M T offset
  | succ n ih =>
    simp only [chain,powerAdd,powerStep,expanded,ih]

/-- Applying the maximal power which need not be zero isolates the
first coefficient vector of a Horner sum. -/
theorem isolateHead (T : Linear M) (w : Nat → V) (n m : Nat)
    (hnil : ∀ x, power M T (n+1) x=M.zero) :
    power M T n (chain M T w (m+1))=power M T n (w 0) := by
  simp only [chain,powerAdd,powerStep,hnil,M.addZero]

/-- Peeling induction at fixed maximal power S=k+n.  The hypothesis
of top independence remains at this same maximal power, even as
the length n decreases and the starting power k increases. -/
theorem peel {I : Type i} (T : Linear M) (js : List I) (v : I → V)
    (n k : Nat) (a : Nat → I → K)
    (hnil : ∀ x, power M T (k+n) x=M.zero)
    (htop : ∀ c : I → K,
      power M T (k+n-1) (combine M c v js)=M.zero →
      ∀ j, c j=M.zeroK)
    (hrel : power M T k (chain M T (fun i=>combine M (a i) v js) n)=M.zero) :
    ∀ i, i<n → ∀ j, a i j=M.zeroK := by
  induction n generalizing k a with
  | zero =>
    intro i hi
    omega
  | succ n ih =>
    have h0 : ∀ j, a 0 j=M.zeroK := by
      apply htop
      have heq := congrArg (power M T n) hrel
      rw [powerZero,powerComp,show n+k=k+n from Nat.add_comm n k] at heq
      have hkill : ∀ x, power M T (k+n+1) x=M.zero := by
        intro x
        simpa only [Nat.add_assoc] using hnil x
      rw [show k+(n+1)-1=k+n from by omega]
      rw [isolateHead M T _ (k+n) n hkill] at heq
      exact heq
    have htail :
        power M T (k+1) (chain M T (fun i=>combine M (a (i+1)) v js) n)=M.zero := by
      simp only [chain,powerStep,combineZero M (a 0) v js h0,M.zeroAdd] at hrel
      exact hrel
    have hk : k+1+n=k+(n+1) := by omega
    have hshift := ih (k+1) (fun i=>a (i+1))
      (by rw [hk]; exact hnil) (by rw [hk]; exact htop) htail
    intro i hi j
    cases i with
    | zero => exact h0 j
    | succ t => exact hshift t (by omega) j

/-- The complete finite-chain independence statement.  The
expanded sum at offset zero is exactly a finite ordered linear
combination of the vectors T^j v_i. -/
theorem hornerIndependent {I : Type i} (N T : Linear M)
    (s : Nat) (js : List I) (u v : I → V)
    (h : DefectIndependent M N T (s-1) js u)
    (hlink : ∀ j, N.toFun (v j)=T.toFun (u j))
    (hnil : ∀ x, power M T s x=M.zero)
    (a : Nat → I → K)
    (hrel : expanded M T (fun i=>combine M (a i) v js) 0 s=M.zero) :
    ∀ i, i<s → ∀ j, a i j=M.zeroK := by
  apply peel M T js v s 0 a
  · simpa only [Nat.zero_add] using hnil
  · simpa only [Nat.zero_add] using (topIndependent M N T (s-1) js u v h hlink)
  · rw [chainExpansion]
    exact hrel

/-- Direct finite block sum with the actual vectors T^j(v_i), so
that coefficients multiply the chain vectors, not their untransformed
generators.  At offset zero and length s this is Σ_{0≤j<s} Σ_i
a(j,i) T^j(v_i), in the order of the listed indices. -/
def vectorSum {I : Type i} (T : Linear M) (js : List I) (v : I → V)
    (a : Nat → I → K) (offset : Nat) : Nat → V
  | 0 => M.zero
  | n+1 => M.add (combine M (a 0) (fun i=>power M T offset (v i)) js)
      (vectorSum T js v (fun j=>a (j+1)) (offset+1) n)

/-- Applying a power of T after taking coefficients is the same as
taking coefficients of the chain vectors. -/
theorem vectorExpansion {I : Type i} (T : Linear M) (js : List I) (v : I → V)
    (a : Nat → I → K) (offset n : Nat) :
    expanded M T (fun j=>combine M (a j) v js) offset n=
      vectorSum M T js v a offset n := by
  induction n generalizing offset a with
  | zero => rfl
  | succ n ih =>
    change M.add ((powerMap M T offset).toFun (combine M (a 0) v js))
      (expanded M T (fun j=>combine M (a (j+1)) v js) (offset+1) n)=_
    rw [combineMap,ih]
    rfl

/-- All coefficients of every relation of the displayed chain
vectors must vanish.  There is no hypothesis of independence of
these vectors, only the independence of the initial defect cosets. -/
theorem chainsIndependent {I : Type i} (N T : Linear M)
    (s : Nat) (js : List I) (u v : I → V)
    (h : DefectIndependent M N T (s-1) js u)
    (hlink : ∀ j, N.toFun (v j)=T.toFun (u j))
    (hnil : ∀ x, power M T s x=M.zero)
    (a : Nat → I → K)
    (hrel : vectorSum M T js v a 0 s=M.zero) :
    ∀ i, i<s → ∀ j, a i j=M.zeroK := by
  apply hornerIndependent M N T s js u v h hlink hnil a
  rw [vectorExpansion]
  exact hrel

/-- The arbitrary finite-family specialization, summing each
generator index exactly once by Fin enumeration. -/
theorem finiteChains (N T : Linear M) (s d : Nat)
    (u v : Fin d → V)
    (h : DefectIndependent M N T (s-1) (List.finRange d) u)
    (hlink : ∀ j, N.toFun (v j)=T.toFun (u j))
    (hnil : ∀ x, power M T s x=M.zero)
    (a : Nat → Fin d → K)
    (hrel : vectorSum M T (List.finRange d) v a 0 s=M.zero) :
    ∀ i, i<s → ∀ j, a i j=M.zeroK :=
  chainsIndependent M N T s (List.finRange d) u v h hlink hnil a hrel

/-- Equivalently, coefficients may be indexed directly by the
finite matrix of chain exponents and generator indices. -/
def extendFinite {I : Type i} {s : Nat} (a : Fin s → I → K) (j : Nat) : I → K :=
  if h : j<s then a ⟨j,h⟩ else fun _=>M.zeroK

theorem finiteMatrix (N T : Linear M) (s d : Nat)
    (u v : Fin d → V)
    (h : DefectIndependent M N T (s-1) (List.finRange d) u)
    (hlink : ∀ j, N.toFun (v j)=T.toFun (u j))
    (hnil : ∀ x, power M T s x=M.zero)
    (a : Fin s → Fin d → K)
    (hrel : vectorSum M T (List.finRange d) v (extendFinite M a) 0 s=M.zero) :
    ∀ i j, a i j=M.zeroK := by
  intro i j
  have he := finiteChains M N T s d u v h hlink hnil
    (extendFinite M a) hrel i.val i.isLt j
  simpa only [extendFinite,i.isLt,dite_eq_left] using he

/-- Two-block version of independence for images in the exceptional
case.  No new premise about T u and T v is assumed. -/
theorem squareImages {I : Type i} (N T : Linear M) (js : List I)
    (u v : I → V) (h : DefectIndependent M N T 1 js u)
    (hlink : ∀ j, N.toFun (v j)=T.toFun (u j))
    (hNu : ∀ j, N.toFun (u j)=M.zero)
    (hsmul : ∀ c, M.smul c M.zero=M.zero)
    (a b : I → K)
    (hrel : M.add (combine M a (fun j=>T.toFun (u j)) js)
      (combine M b (fun j=>T.toFun (v j)) js)=M.zero) :
    (∀ j, a j=M.zeroK) ∧ (∀ j, b j=M.zeroK) := by
  let w := M.add (combine M a u js) (combine M b v js)
  have hw : power M T 1 w=M.zero := by
    change T.toFun w=M.zero
    simp only [w,T.mapAdd,combineMap]
    exact hrel
  have hb : ∀ j, b j=M.zeroK := by
    apply h b w hw
    unfold w
    rw [N.mapAdd,combineZeroVec M a N u js hNu hsmul,M.zeroAdd,combineMap]
    exact combineCongr M b _ _ js hlink
  have ha : ∀ j, a j=M.zeroK := by
    apply h a M.zero (powerZero M T 1)
    rw [N.mapZero]
    rw [combineZero M b _ js hb,M.addZero] at hrel
    exact hrel.symm
  exact ⟨ha,hb⟩

/-- Square-zero exceptional strengthening.  Every coefficient in
a relation of all four displayed vector blocks must vanish. -/
theorem squareIndependent {I : Type i} (N T : Linear M) (js : List I)
    (u v : I → V) (h : DefectIndependent M N T 1 js u)
    (hlink : ∀ j, N.toFun (v j)=T.toFun (u j))
    (hNu : ∀ j, N.toFun (u j)=M.zero)
    (hT : ∀ x, T.toFun (T.toFun x)=M.zero)
    (hsmul : ∀ c, M.smul c M.zero=M.zero)
    (a b c d : I → K)
    (hrel : M.add (M.add (combine M a u js) (combine M b v js))
      (M.add (combine M c (fun j=>T.toFun (u j)) js)
        (combine M d (fun j=>T.toFun (v j)) js))=M.zero) :
    (∀ j, a j=M.zeroK) ∧ (∀ j, b j=M.zeroK) ∧
    (∀ j, c j=M.zeroK) ∧ (∀ j, d j=M.zeroK) := by
  have he := congrArg T.toFun hrel
  rw [T.mapZero,T.mapAdd,T.mapAdd,T.mapAdd,
    combineZeroVec M c T (fun j=>T.toFun (u j)) js (fun j=>hT (u j)) hsmul,
    combineZeroVec M d T (fun j=>T.toFun (v j)) js (fun j=>hT (v j)) hsmul,
    M.zeroAdd,M.addZero,combineMap,combineMap] at he
  have ⟨ha,hb⟩ := squareImages M N T js u v h hlink hNu hsmul a b he
  rw [combineZero M a u js ha,combineZero M b v js hb,M.zeroAdd,M.zeroAdd] at hrel
  have ⟨hc,hd⟩ := squareImages M N T js u v h hlink hNu hsmul c d hrel
  exact ⟨ha,hb,hc,hd⟩

/-- Four independent blocks, each indexed by the same arbitrary
finite generator family.  In a finite-dimensional vector space
this lemma supplies the four-per-defect-vector dimension bound. -/
theorem finiteSquares (N T : Linear M) (n : Nat)
    (u v : Fin n → V)
    (h : DefectIndependent M N T 1 (List.finRange n) u)
    (hlink : ∀ j, N.toFun (v j)=T.toFun (u j))
    (hNu : ∀ j, N.toFun (u j)=M.zero)
    (hT : ∀ x, T.toFun (T.toFun x)=M.zero)
    (hsmul : ∀ c, M.smul c M.zero=M.zero)
    (a b c d : Fin n → K)
    (hrel : M.add (M.add (combine M a u (List.finRange n)) (combine M b v (List.finRange n)))
      (M.add (combine M c (fun j=>T.toFun (u j)) (List.finRange n))
        (combine M d (fun j=>T.toFun (v j)) (List.finRange n)))=M.zero) :
    (∀ j, a j=M.zeroK) ∧ (∀ j, b j=M.zeroK) ∧
    (∀ j, c j=M.zeroK) ∧ (∀ j, d j=M.zeroK) :=
  squareIndependent M N T (List.finRange n) u v h hlink hNu hT hsmul a b c d hrel

#print axioms Chains.combine
#print axioms Chains.combineZero
#print axioms Chains.combineMap
#print axioms Chains.combineCongr
#print axioms Chains.combineZeroVec
#print axioms Chains.powerZero
#print axioms Chains.powerAdd
#print axioms Chains.powerSmul
#print axioms Chains.powerMap
#print axioms Chains.powerComp
#print axioms Chains.powerStep
#print axioms Chains.DefectIndependent
#print axioms Chains.topIndependent
#print axioms Chains.chainExpansion
#print axioms Chains.isolateHead
#print axioms Chains.peel
#print axioms Chains.hornerIndependent
#print axioms Chains.vectorSum
#print axioms Chains.vectorExpansion
#print axioms Chains.chainsIndependent
#print axioms Chains.finiteChains
#print axioms Chains.extendFinite
#print axioms Chains.finiteMatrix
#print axioms Chains.squareImages
#print axioms Chains.squareIndependent
#print axioms Chains.finiteSquares

end Chains

/-! Algebra needed for fixed classes of two commuting cyclic actions.
The scalar sort is arbitrary: each scalar acts additively, and acts compatibly
with the given endomorphisms. No field laws are needed in the argument. -/

namespace Fixed
variable {k M : Type} [Zero M] [Add M] [Neg M]

def iter (F : M → M) : Nat → M → M
  | 0, x => x
  | n + 1, x => F (iter F n x)

structure Data (k M : Type) [Zero M] [Add M] [Neg M] where
  N : M → M
  T : M → M
  act : k → M → M
  r : Nat
  s : Nat
  hr : 2 ≤ r
  hs : 2 ≤ s
  nNil : ∀ x, iter N r x = 0
  tNil : ∀ x, iter T s x = 0
  NT : ∀ x, N (T x) = T (N x)
  add_assoc : ∀ x y z : M, (x + y) + z = x + (y + z)
  add_comm : ∀ x y : M, x + y = y + x
  zero_add : ∀ x : M, 0 + x = x
  add_zero : ∀ x : M, x + 0 = x
  add_neg : ∀ x : M, x + -x = 0
  neg_add : ∀ x : M, -x + x = 0
  act_add : ∀ a x y, act a (x + y) = act a x + act a y
  act_zero : ∀ a, act a 0 = 0
  N_add : ∀ x y, N (x + y) = N x + N y
  N_zero : N 0 = 0
  N_act : ∀ a x, N (act a x) = act a (N x)
  T_add : ∀ x y, T (x + y) = T x + T y
  T_zero : T 0 = 0
  T_act : ∀ a x, T (act a x) = act a (T x)

namespace Data
variable (D : Data k M)

def X (x : M) := x + D.N x
def Y (x : M) := x + D.T x
def K (x : M) := iter D.N (D.r - 1) x = 0
def L (x : M) := iter D.T (D.s - 1) x = 0

section
include D

theorem add_left_cancel {x y z : M} (h : x + y = x + z) : y = z := by
  have h' := congrArg (fun a => -x + a) h
  change -x + (x + y) = -x + (x + z) at h'
  rwa [← D.add_assoc, ← D.add_assoc, D.neg_add, D.zero_add, D.zero_add] at h'

theorem add_right_cancel {x y z : M} (h : y + x = z + x) : y = z := by
  rw [D.add_comm y x, D.add_comm z x] at h
  exact D.add_left_cancel h

theorem neg_zero : -(0 : M) = 0 := by
  exact (D.zero_add (-0)).symm.trans (D.add_neg 0)

theorem neg_neg (x : M) : - -x = x := D.add_left_cancel ((D.add_neg (-x)).trans (D.neg_add x).symm)

theorem add_swap (a b c d : M) : a + b + (c + d) = a + c + (b + d) := by
  rw [D.add_assoc, ← D.add_assoc b, D.add_comm b c, D.add_assoc c, D.add_assoc a]

theorem neg_add_neg (x y : M) : -(x + y) = -x + -y := by
  apply D.add_left_cancel (x := x + y)
  rw [D.add_neg, D.add_swap x y, D.add_neg, D.add_neg, D.zero_add]

end

theorem N_neg (x : M) : D.N (-x) = -D.N x := by
  apply D.add_left_cancel (x := D.N x)
  rw [← D.N_add, D.add_neg, D.N_zero, D.add_neg]

theorem T_neg (x : M) : D.T (-x) = -D.T x := by
  apply D.add_left_cancel (x := D.T x)
  rw [← D.T_add, D.add_neg, D.T_zero, D.add_neg]

theorem act_neg (a : k) (x : M) : D.act a (-x) = -D.act a x := by
  apply D.add_left_cancel (x := D.act a x)
  rw [← D.act_add, D.add_neg, D.act_zero, D.add_neg]

omit [Zero M] [Neg M] in
theorem iterate_combine (F : M → M) (h : ∀ x y, F (x + y) = F x + F y)
    (n : Nat) (x y : M) : iter F n (x + y) = iter F n x + iter F n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih, h, iter, iter]

omit [Zero M] [Add M] [Neg M] in
theorem iterate_commute (F G : M → M) (h : ∀ x, F (G x) = G (F x))
    (n : Nat) (x : M) : iter F n (G x) = G (iter F n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih, h, iter]

omit [Add M] [Neg M] in
theorem iterate_origin (F : M → M) (h : F 0 = 0) (n : Nat) : iter F n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih, h]

theorem K_zero : D.K 0 := iterate_origin D.N D.N_zero _

theorem K_add {x y : M} (hx : D.K x) (hy : D.K y) : D.K (x + y) := by
  unfold K at *
  rw [iterate_combine D.N D.N_add, hx, hy, D.zero_add]

theorem K_neg {x : M} (hx : D.K x) : D.K (-x) := by
  unfold K at *
  rw [iterate_commute D.N Neg.neg D.N_neg, hx, D.neg_zero]

theorem K_act (a : k) {x : M} (hx : D.K x) : D.K (D.act a x) := by
  unfold K at *
  rw [iterate_commute D.N (D.act a) (D.N_act a), hx, D.act_zero]

theorem N_K (x : M) : D.K (D.N x) := by
  unfold K
  have h := D.hr
  rw [iterate_commute D.N D.N (fun _ => rfl)]
  change iter D.N (D.r - 1 + 1) x = 0
  rw [show D.r - 1 + 1 = D.r by omega]
  exact D.nNil x

theorem L_zero : D.L 0 := iterate_origin D.T D.T_zero _

theorem L_add {x y : M} (hx : D.L x) (hy : D.L y) : D.L (x + y) := by
  unfold L at *
  rw [iterate_combine D.T D.T_add, hx, hy, D.zero_add]

theorem L_neg {x : M} (hx : D.L x) : D.L (-x) := by
  unfold L at *
  rw [iterate_commute D.T Neg.neg D.T_neg, hx, D.neg_zero]

theorem L_act (a : k) {x : M} (hx : D.L x) : D.L (D.act a x) := by
  unfold L at *
  rw [iterate_commute D.T (D.act a) (D.T_act a), hx, D.act_zero]

theorem T_L (x : M) : D.L (D.T x) := by
  unfold L
  have h := D.hs
  rw [iterate_commute D.T D.T (fun _ => rfl)]
  change iter D.T (D.s - 1 + 1) x = 0
  rw [show D.s - 1 + 1 = D.s by omega]
  exact D.tNil x

end Data
end Fixed

#print axioms Fixed.iter
#print axioms Fixed.Data.X
#print axioms Fixed.Data.Y
#print axioms Fixed.Data.K
#print axioms Fixed.Data.L
#print axioms Fixed.Data.add_left_cancel
#print axioms Fixed.Data.add_right_cancel
#print axioms Fixed.Data.neg_zero
#print axioms Fixed.Data.neg_neg
#print axioms Fixed.Data.add_swap
#print axioms Fixed.Data.neg_add_neg
#print axioms Fixed.Data.N_neg
#print axioms Fixed.Data.T_neg
#print axioms Fixed.Data.act_neg
#print axioms Fixed.Data.iterate_combine
#print axioms Fixed.Data.iterate_commute
#print axioms Fixed.Data.iterate_origin
#print axioms Fixed.Data.K_zero
#print axioms Fixed.Data.K_add
#print axioms Fixed.Data.K_neg
#print axioms Fixed.Data.K_act
#print axioms Fixed.Data.N_K
#print axioms Fixed.Data.L_zero
#print axioms Fixed.Data.L_add
#print axioms Fixed.Data.L_neg
#print axioms Fixed.Data.L_act
#print axioms Fixed.Data.T_L


/-! Pascal coefficients and divisibility of the interior of a prime row. -/

namespace Fixed

def coeff : Nat → Nat → Nat
  | 0, 0 => 1
  | _ + 1, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => coeff n k + coeff n (k + 1)

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ (∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b)

theorem coeff_zero (n : Nat) : coeff n 0 = 1 := by
  cases n <;> rfl

theorem coeff_gt {n i : Nat} (h : n < i) : coeff n i = 0 := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i => rfl
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [coeff, ih (i := i) (by omega), ih (i := i + 1) (by omega), Nat.add_zero]

theorem coeff_diag (n : Nat) : coeff n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [coeff, ih, coeff_gt (Nat.lt_succ_self n), Nat.add_zero]

/-- Count choices of a subset with one marked element in either order. -/
theorem coeff_mark (n i : Nat) :
    (i + 1) * coeff (n + 1) (i + 1) = (n + 1) * coeff n i := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [coeff_gt (n := 1) (i := i + 1 + 1) (by omega),
          coeff_gt (n := 0) (i := i + 1) (by omega), Nat.mul_zero, Nat.mul_zero]
  | succ n ih =>
    cases i with
    | zero =>
      have t := ih 0
      rw [Nat.one_mul, coeff_zero, Nat.mul_one] at t
      rw [Nat.one_mul, coeff_zero, Nat.mul_one, coeff, coeff_zero, t, Nat.add_comm]
    | succ i =>
      rw [coeff, Nat.mul_add,
          Nat.succ_mul (i + 1) (coeff (n + 1) (i + 1)), ih i, ih (i + 1),
          Nat.succ_mul (n + 1) (coeff (n + 1) (i + 1)),
          Nat.add_right_comm, ← Nat.mul_add, coeff]

theorem prime_coeff {p : Nat} (hp : IsPrime p) (i : Nat) (h : 0 < i) (h' : i < p) :
    p ∣ coeff p i := by
  cases p with
  | zero => omega
  | succ p =>
    cases i with
    | zero => omega
    | succ i =>
      have hd : p + 1 ∣ (i + 1) * coeff (p + 1) (i + 1) :=
        ⟨coeff p i, coeff_mark p i⟩
      exact (hp.2 _ _ hd).resolve_left (fun hi => Nat.not_le.mpr h' (Nat.le_of_dvd h hi))

end Fixed

#print axioms Fixed.coeff
#print axioms Fixed.IsPrime
#print axioms Fixed.coeff_zero
#print axioms Fixed.coeff_gt
#print axioms Fixed.coeff_diag
#print axioms Fixed.coeff_mark
#print axioms Fixed.prime_coeff

/-!
The cyclic norm, from the prime and additive characteristic only.
`pascalWalk n f` evaluates (1 + shift)^n on f at index zero.  First
derive the binomial formula, then use prime-step cancellation on
arithmetic subsequences.  A one-place delay inserts the zero initial
value needed for the translation part of the affine action.
-/
namespace Fixed
variable {k M : Type} [Zero M] [Add M] [Neg M]

def times : Nat → M → M
  | 0, _ => 0
  | n+1, x => times n x + x

def pascalWalk : Nat → (Nat → M) → M
  | 0, f => f 0
  | n+1, f => pascalWalk n f + pascalWalk n (fun j => f (j+1))

def binPart (n : Nat) (f : Nat → M) : Nat → M
  | 0 => 0
  | m+1 => binPart n f m + times (coeff n m) (f m)

def delayOrbit (F : M → M) (a : M) : Nat → M
  | 0 => 0
  | i+1 => iter F i a

omit [Zero M] [Neg M] in
theorem walk_add_steps (a b : Nat) (f : Nat → M) :
    pascalWalk (a+b) f = pascalWalk b (fun j => pascalWalk a (fun i => f (i+j))) := by
  induction b generalizing f with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, pascalWalk, ih, ih, pascalWalk]
    simp only [Nat.add_assoc]

omit [Zero M] [Neg M] in
theorem walk_stride (t : Nat) (ht : ∀ f : Nat → M, pascalWalk t f = f 0 + f t)
    (n : Nat) (f : Nat → M) :
    pascalWalk (t*n) f = pascalWalk n (fun i => f (t*i)) := by
  induction n generalizing f with
  | zero => rw [Nat.mul_zero, pascalWalk, pascalWalk, Nat.mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, walk_add_steps, ht, ih, ih, pascalWalk]
    simp only [Nat.mul_succ, Nat.add_zero]

omit [Zero M] [Neg M] in
theorem walk_linear (F : M → M) (h : ∀ x y, F (x+y) = F x + F y)
    (n : Nat) (f : Nat → M) :
    pascalWalk n (fun i => F (f i)) = F (pascalWalk n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pascalWalk, pascalWalk, h, ih, ih (fun j => f (j+1))]

omit [Zero M] [Neg M] in
theorem walk_orbit (F : M → M) (h : ∀ x y, F (x+y) = F x + F y)
    (n : Nat) (a : M) :
    pascalWalk n (fun i => iter F i a) = iter (fun w => w + F w) n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pascalWalk, show (fun i => iter F (i+1) a) = (fun i => F (iter F i a)) from rfl,
      walk_linear F h n (fun i => iter F i a), ih, iter]

namespace Data
variable (D : Data k M)

/-- Prime powers and the characteristic condition on the additive group. -/
def Powers : Prop :=
  ∃ p e d : Nat, IsPrime p ∧ (∀ x : M, times p x = 0) ∧ D.r = p^e ∧ D.s = p^d

section
include D

theorem times_one (x : M) : times 1 x = x := D.zero_add x

theorem times_add (m n : Nat) (x : M) : times (m+n) x = times m x + times n x := by
  induction n with
  | zero => exact (D.add_zero _).symm
  | succ n ih => rw [Nat.add_succ, times, ih, D.add_assoc, times]

theorem times_dvd {p n : Nat} (hc : ∀ x : M, times p x = 0) (h : p ∣ n) (x : M) :
    times n x = 0 := by
  obtain ⟨b, rfl⟩ := h
  induction b with
  | zero => rw [Nat.mul_zero, times]
  | succ b ih => rw [Nat.mul_succ, D.times_add, ih, hc, D.zero_add]

/-- Pascal's recurrence for partial sums, including the boundary term. -/
theorem binPart_step (n : Nat) (f : Nat → M) (m : Nat) :
    binPart (n+1) f (m+1) =
      binPart n (fun i => f (i+1)) m + (binPart n f m + times (coeff n m) (f m)) := by
  induction m with
  | zero => simp only [binPart, coeff_zero, D.zero_add]
  | succ m ih =>
    rw [binPart, ih, coeff, D.times_add, binPart,
      binPart, D.add_swap]

theorem walk_binomial (n : Nat) (f : Nat → M) :
    pascalWalk n f = binPart n f (n+1) := by
  induction n generalizing f with
  | zero => simp only [pascalWalk, binPart, coeff_zero, D.times_one, D.zero_add]
  | succ n ih =>
    rw [pascalWalk, ih, ih, D.binPart_step, coeff_gt (Nat.lt_succ_self n),
      times, D.add_zero, D.add_comm]

theorem walk_prime {p : Nat} (hp : IsPrime p) (hc : ∀ x : M, times p x = 0)
    (f : Nat → M) : pascalWalk p f = f 0 + f p := by
  have cut (i : Nat) (hi : i < p) : binPart p f (i+1) = f 0 := by
    induction i with
    | zero => rw [binPart, coeff_zero, D.times_one, binPart, D.zero_add]
    | succ i ih =>
      rw [binPart, ih (Nat.lt_of_succ_lt hi),
        D.times_dvd hc (prime_coeff hp (i+1) (Nat.succ_pos _) hi), D.add_zero]
  have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  have top := cut (p-1) (by omega)
  rw [Nat.sub_add_cancel hpos] at top
  rw [D.walk_binomial, binPart, top, coeff_diag, D.times_one]

theorem walk_prime_power {p : Nat} (hp : IsPrime p) (hc : ∀ x : M, times p x = 0)
    (e : Nat) (f : Nat → M) : pascalWalk (p^e) f = f 0 + f (p^e) := by
  induction e generalizing f with
  | zero => rw [Nat.pow_zero]; rfl
  | succ e ih =>
    rw [Nat.pow_succ, walk_stride _ ih, D.walk_prime hp hc, Nat.mul_zero]

theorem affine_increment (Z : M → M) (hz : ∀ x y, Z (x+y) = Z x + Z y)
    (hz0 : Z 0 = 0) (a : M) (n : Nat) :
    iter (fun w => a + Z w) (n+1) 0 = iter (fun w => a + Z w) n 0 + iter Z n a := by
  induction n with
  | zero => simp only [iter, hz0, D.add_zero, D.zero_add]
  | succ n ih =>
    conv => lhs; rw [iter, ih, hz, ← D.add_assoc]
    rfl

theorem walk_delay (F : M → M) (h : ∀ x y, F (x+y) = F x + F y)
    (h0 : F 0 = 0) (n : Nat) (a : M) :
    pascalWalk n (delayOrbit F a) = iter (fun w => a + (w + F w)) n 0 := by
  have hadd (x y : M) : x+y + F (x+y) = (x + F x) + (y + F y) := by
    rw [h, D.add_swap]
  have hzero : 0 + F 0 = 0 := by rw [h0, D.zero_add]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pascalWalk, ih, show (fun i => delayOrbit F a (i+1)) = (fun i => iter F i a) from rfl,
      walk_orbit F h, D.affine_increment (fun w => w + F w) hadd hzero]

theorem prime_period (F : M → M) (h : ∀ x y, F (x+y) = F x + F y)
    {p e r : Nat} (hp : IsPrime p) (hc : ∀ x : M, times p x = 0)
    (hr : r = p^e) (hnil : ∀ x, iter F r x = 0) (a : M) :
    iter (fun w => w + F w) r a = a := by
  subst r
  rw [← walk_orbit F h, D.walk_prime_power hp hc, iter, hnil, D.add_zero]

theorem prime_norm (F : M → M) (h : ∀ x y, F (x+y) = F x + F y) (h0 : F 0 = 0)
    {p e r : Nat} (hp : IsPrime p) (hc : ∀ x : M, times p x = 0)
    (hr : r = p^e) (hr2 : 2 ≤ r) (a : M) :
    iter (fun w => a + (w + F w)) r 0 = iter F (r-1) a := by
  rw [← D.walk_delay F h h0, hr, D.walk_prime_power hp hc, delayOrbit,
    D.zero_add, ← hr]
  exact (congrArg (delayOrbit F a) (show r = r-1+1 by omega)).trans rfl

end

theorem X_add (x y : M) : D.X (x+y) = D.X x + D.X y := by
  unfold X
  rw [D.N_add, D.add_swap]

theorem Y_add (x y : M) : D.Y (x+y) = D.Y x + D.Y y := by
  unfold Y
  rw [D.T_add, D.add_swap]

theorem X_zero : D.X 0 = 0 := by rw [X, D.N_zero, D.zero_add]

theorem Y_zero : D.Y 0 = 0 := by rw [Y, D.T_zero, D.zero_add]

theorem XY (x : M) : D.X (D.Y x) = D.Y (D.X x) := by
  unfold X Y
  rw [D.N_add, D.T_add, D.NT, D.add_swap]

theorem X_period (h : D.Powers) (a : M) : iter D.X D.r a = a := by
  obtain ⟨_, _, _, hp, hc, hr, _⟩ := h
  exact D.prime_period D.N D.N_add hp hc hr D.nNil a

theorem Y_period (h : D.Powers) (a : M) : iter D.Y D.s a = a := by
  obtain ⟨_, _, _, hp, hc, _, hs⟩ := h
  exact D.prime_period D.T D.T_add hp hc hs D.tNil a

theorem X_norm (h : D.Powers) (a : M) :
    iter (fun x => a + D.X x) D.r 0 = iter D.N (D.r-1) a := by
  obtain ⟨_, _, _, hp, hc, hr, _⟩ := h
  exact D.prime_norm D.N D.N_add D.N_zero hp hc hr D.hr a

theorem Y_norm (h : D.Powers) (a : M) :
    iter (fun x => a + D.Y x) D.s 0 = iter D.T (D.s-1) a := by
  obtain ⟨_, _, _, hp, hc, _, hs⟩ := h
  exact D.prime_norm D.T D.T_add D.T_zero hp hc hs D.hs a

end Data
end Fixed

#print axioms Fixed.times
#print axioms Fixed.pascalWalk
#print axioms Fixed.binPart
#print axioms Fixed.delayOrbit
#print axioms Fixed.walk_add_steps
#print axioms Fixed.walk_stride
#print axioms Fixed.walk_linear
#print axioms Fixed.walk_orbit
#print axioms Fixed.Data.Powers
#print axioms Fixed.Data.times_one
#print axioms Fixed.Data.times_add
#print axioms Fixed.Data.times_dvd
#print axioms Fixed.Data.binPart_step
#print axioms Fixed.Data.walk_binomial
#print axioms Fixed.Data.walk_prime
#print axioms Fixed.Data.walk_prime_power
#print axioms Fixed.Data.affine_increment
#print axioms Fixed.Data.walk_delay
#print axioms Fixed.Data.prime_period
#print axioms Fixed.Data.prime_norm
#print axioms Fixed.Data.X_add
#print axioms Fixed.Data.Y_add
#print axioms Fixed.Data.X_zero
#print axioms Fixed.Data.Y_zero
#print axioms Fixed.Data.XY
#print axioms Fixed.Data.X_period
#print axioms Fixed.Data.Y_period
#print axioms Fixed.Data.X_norm
#print axioms Fixed.Data.Y_norm

namespace Fixed
variable {k M : Type} [Zero M] [Add M] [Neg M]

/-- Sum of the first n terms of an orbit, beginning at the zeroth iterate. -/
def orbitSum (Z : M → M) : Nat → M → M
  | 0, _ => 0
  | n+1, x => orbitSum Z n x + iter Z n x

namespace Data
variable (D : Data k M)

include D in
theorem orbitSum_eq_affine (Z : M → M) (hz : ∀ x y, Z (x+y) = Z x + Z y)
    (hz0 : Z 0 = 0) (n : Nat) (a : M) :
    orbitSum Z n a = iter (fun x => a + Z x) n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbitSum, ih, D.affine_increment Z hz hz0]

theorem X_norm_sum (h : D.Powers) (a : M) :
    orbitSum D.X D.r a = iter D.N (D.r-1) a := by
  rw [D.orbitSum_eq_affine D.X D.X_add D.X_zero, D.X_norm h]

theorem Y_norm_sum (h : D.Powers) (a : M) :
    orbitSum D.Y D.s a = iter D.T (D.s-1) a := by
  rw [D.orbitSum_eq_affine D.Y D.Y_add D.Y_zero, D.Y_norm h]

end Data
end Fixed

#print axioms Fixed.orbitSum
#print axioms Fixed.Data.orbitSum_eq_affine
#print axioms Fixed.Data.X_norm_sum
#print axioms Fixed.Data.Y_norm_sum

/-!
Crossed maps on cyclic groups and their product. We use functions on
natural exponents with period equations, i.e. on the presentation by
periodic exponents. The addition law is required at *all* exponents.
No choice of lifts of residues is needed.
-/
namespace Fixed.Data
variable {k M : Type}

theorem pair_iter_sum (F : M → M) (m n : Nat) (w : M) :
    iter F (m+n) w = iter F m (iter F n w) := by
  induction m with
  | zero => rw [Nat.zero_add, iter]
  | succ m ih => rw [Nat.succ_add, iter, ih, iter]

theorem pair_slide (F G : M → M) (h : ∀ w, F (G w) = G (F w))
    (n : Nat) (w : M) : F (iter G n w) = iter G n (F w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, h, ih, iter]

theorem pair_slide_powers (F G : M → M) (h : ∀ w, F (G w) = G (F w))
    (m n : Nat) (w : M) : iter F m (iter G n w) = iter G n (iter F m w) := by
  exact (pair_slide (iter G n) F (fun t => (pair_slide F G h n t).symm) m w).symm

variable [Zero M] [Add M] [Neg M] (D : Data k M)

/-- Local crossed map for the action X on periodic exponents. -/
def Local (z : Nat → M) : Prop :=
  (∀ i, z (i+D.r) = z i) ∧ ∀ i j, z (i+j) = z i + iter D.X i (z j)

/-- Crossed map for the two actions, with both period equations. -/
def Global (z : Nat → Nat → M) : Prop :=
  (∀ i j, z (i+D.r) j = z i j) ∧ (∀ i j, z i (j+D.s) = z i j) ∧
  ∀ i j m n, z (i+m) (j+n) = z i j + iter D.X i (iter D.Y j (z m n))

include D in
theorem pair_affine (F : M → M) (h : ∀ a b, F (a+b) = F a + F b)
    (u : M) (i : Nat) (w : M) :
    iter (fun a => u + F a) i w = iter (fun a => u + F a) i 0 + iter F i w := by
  induction i with
  | zero => exact (D.zero_add w).symm
  | succ i ih =>
    rw [iter, ih, h, iter, iter, D.add_assoc]

include D in
theorem pair_origin {z : Nat → M} {F : M → M}
    (h : ∀ i j, z (i+j) = z i + iter F i (z j)) : z 0 = 0 := by
  have h0 : z 0 = z 0 + z 0 := h 0 0
  exact D.add_left_cancel (h0.symm.trans (D.add_zero _).symm)

include D in
theorem pair_uniqueness {z : Nat → M} {F : M → M}
    (h : ∀ i j, z (i+j) = z i + iter F i (z j))
    (i : Nat) : z i = iter (fun w => z 1 + F w) i 0 := by
  induction i with
  | zero => exact D.pair_origin h
  | succ i ih =>
    calc
      z (i+1) = z (1+i) := by rw [Nat.add_comm]
      _ = z 1 + F (z i) := h 1 i
      _ = _ := by rw [ih]; rfl

theorem local_ext {z z' : Nat → M} (hz : D.Local z) (hz' : D.Local z')
    (h : z 1 = z' 1) : z = z' := by
  funext i
  rw [D.pair_uniqueness hz.2 i, D.pair_uniqueness hz'.2 i, h]

theorem restrict {z : Nat → Nat → M} (hz : D.Global z) : D.Local (fun i => z i 0) :=
  ⟨fun i => hz.1 i 0, fun i j => hz.2.2 i 0 j 0⟩

theorem pair_y_law {z : Nat → Nat → M} (hz : D.Global z) :
    ∀ i j, z 0 (i+j) = z 0 i + iter D.Y i (z 0 j) :=
  fun i j => hz.2.2 0 i 0 j

theorem pair_decompose {z : Nat → Nat → M} (hz : D.Global z) (i j : Nat) :
    z i j = z i 0 + iter D.X i (z 0 j) := by
  simpa only [Nat.add_zero, Nat.zero_add, iter] using hz.2.2 i 0 0 j

theorem global_ext {z z' : Nat → Nat → M} (hz : D.Global z) (hz' : D.Global z')
    (h : z 1 0 = z' 1 0) (h' : z 0 1 = z' 0 1) : z = z' := by
  funext i j
  have hx : z i 0 = z' i 0 := congrFun (D.local_ext (D.restrict hz) (D.restrict hz') h) i
  have hy : z 0 j = z' 0 j := by
    rw [D.pair_uniqueness (z := z 0) (D.pair_y_law hz) j,
        D.pair_uniqueness (z := z' 0) (D.pair_y_law hz') j, h']
  rw [D.pair_decompose hz, D.pair_decompose hz', hx, hy]

theorem pair_compat (u v : M) : u + D.X v = v + D.Y u ↔ D.T u = D.N v := by
  unfold X Y
  rw [← D.add_assoc, ← D.add_assoc, D.add_comm v u]
  exact ⟨fun h => (D.add_left_cancel h).symm, fun h => by rw [h]⟩

theorem local_eval (hp : D.Powers) {z : Nat → M} (hz : D.Local z) : D.K (z 1) := by
  unfold K
  rw [← D.X_norm hp, ← D.pair_uniqueness hz.2]
  simpa only [Nat.zero_add, D.pair_origin hz.2] using hz.1 0

theorem global_eval (hp : D.Powers) {z : Nat → Nat → M} (hz : D.Global z) :
    D.K (z 1 0) ∧ D.L (z 0 1) ∧ D.T (z 1 0) = D.N (z 0 1) := by
  refine ⟨D.local_eval hp (D.restrict hz), ?_, ?_⟩
  · have h := D.pair_y_law hz
    unfold L
    rw [← D.Y_norm hp, ← D.pair_uniqueness (z := z 0) h]
    simpa only [Nat.zero_add, D.pair_origin (z := z 0) h] using hz.2.1 0 0
  · apply (D.pair_compat _ _).mp
    exact (D.pair_decompose hz 1 1).symm.trans (hz.2.2 0 1 1 0)

theorem Local_iff (hp : D.Powers) (u : M) : (∃ z, D.Local z ∧ z 1 = u) ↔ D.K u := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact D.local_eval hp hz
  · intro hu
    refine ⟨fun i => iter (fun a => u + D.X a) i 0, ⟨?_, ?_⟩, ?_⟩
    · intro i
      dsimp only
      rw [pair_iter_sum, D.X_norm hp, show iter D.N (D.r-1) u = 0 from hu]
    · intro i j
      dsimp only
      rw [pair_iter_sum, D.pair_affine D.X D.X_add u i]
    · change u + D.X 0 = u
      rw [D.X_zero, D.add_zero]

theorem pair_affine_comm {u v : M} (h : D.T u = D.N v) (w : M) :
    u + D.X (v + D.Y w) = v + D.Y (u + D.X w) := by
  rw [D.X_add, D.Y_add, ← D.add_assoc, ← D.add_assoc, (D.pair_compat u v).mpr h, D.XY]

theorem pair_x_period (hp : D.Powers) {u : M} (hu : D.K u) (w : M) :
    iter (fun a => u + D.X a) D.r w = w := by
  rw [D.pair_affine D.X D.X_add, D.X_norm hp, show iter D.N (D.r-1) u = 0 from hu,
      D.zero_add, D.X_period hp]

theorem pair_y_period (hp : D.Powers) {v : M} (hv : D.L v) (w : M) :
    iter (fun a => v + D.Y a) D.s w = w := by
  rw [D.pair_affine D.Y D.Y_add, D.Y_norm hp, show iter D.T (D.s-1) v = 0 from hv,
      D.zero_add, D.Y_period hp]

/-- Translation part of X^i Y^j, with prescribed affine shifts u and v. -/
def pairMap (u v : M) (i j : Nat) : M :=
  iter (fun a => u + D.X a) i (iter (fun a => v + D.Y a) j 0)

theorem pair_action (u v : M) (i j : Nat) (w : M) :
    iter (fun a => u + D.X a) i (iter (fun a => v + D.Y a) j w) =
      D.pairMap u v i j + iter D.X i (iter D.Y j w) := by
  rw [D.pair_affine D.Y D.Y_add v j w]
  unfold pairMap
  induction i with
  | zero => rfl
  | succ i ih => rw [iter, ih, D.X_add, ← D.add_assoc, iter, iter]

theorem pair_global (hp : D.Powers) {u v : M} (hu : D.K u) (hv : D.L v)
    (h : D.T u = D.N v) : D.Global (D.pairMap u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold pairMap
    rw [pair_iter_sum, D.pair_x_period hp hu]
  · intro i j
    unfold pairMap
    rw [pair_iter_sum, D.pair_y_period hp hv]
  · intro i j m n
    rw [← D.pair_action]
    unfold pairMap
    rw [pair_iter_sum, pair_iter_sum, pair_slide_powers (fun a => u + D.X a)
        (fun a => v + D.Y a) (D.pair_affine_comm h) m j]

theorem Global_iff (hp : D.Powers) (u v : M) :
    (∃ z, D.Global z ∧ z 1 0 = u ∧ z 0 1 = v) ↔ D.K u ∧ D.L v ∧ D.T u = D.N v := by
  constructor
  · rintro ⟨z, hz, rfl, rfl⟩
    exact D.global_eval hp hz
  · rintro ⟨hu, hv, h⟩
    refine ⟨D.pairMap u v, D.pair_global hp hu hv h, ?_, ?_⟩
    · change u + D.X 0 = u
      rw [D.X_zero, D.add_zero]
    · change v + D.Y 0 = v
      rw [D.Y_zero, D.add_zero]

theorem lift_iff (hp : D.Powers) (u : M) :
    (∃ z, D.Global z ∧ z 1 0 = u) ↔ D.K u ∧ ∃ v, D.L v ∧ D.T u = D.N v := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := D.global_eval hp hz
    exact ⟨h.1, z 0 1, h.2⟩
  · rintro ⟨hu, v, hv, h⟩
    obtain ⟨z, hz, hzu, _⟩ := (D.Global_iff hp u v).mpr ⟨hu, hv, h⟩
    exact ⟨z, hz, hzu⟩

theorem exact_restriction_iff (hp : D.Powers) {z : Nat → M} (hz : D.Local z) :
    (∃ Z, D.Global Z ∧ ∀ i, Z i 0 = z i) ↔ ∃ v, D.L v ∧ D.T (z 1) = D.N v := by
  constructor
  · rintro ⟨Z, hZ, he⟩
    exact ((D.lift_iff hp (z 1)).mp ⟨Z, hZ, he 1⟩).2
  · intro h
    obtain ⟨Z, hZ, he⟩ := (D.lift_iff hp (z 1)).mpr ⟨D.local_eval hp hz, h⟩
    exact ⟨Z, hZ, fun i => congrFun (D.local_ext (D.restrict hZ) hz he) i⟩

/- A shift by the coboundary of w is written without subtraction:
z'(g) + w = z(g) + g w. -/
include D in
theorem pair_shift {z z' : Nat → M} {F : M → M}
    (ha : ∀ a b, F (a+b) = F a + F b)
    (hz : ∀ i j, z (i+j) = z i + iter F i (z j))
    (hz' : ∀ i j, z' (i+j) = z' i + iter F i (z' j))
    (w : M) (h : z' 1 + w = z 1 + F w) (i : Nat) :
    z' i + w = z i + iter F i w := by
  induction i with
  | zero => rw [D.pair_origin hz, D.pair_origin hz', iter]
  | succ i ih =>
    have hs : z' (1+i) + w = z (1+i) + iter F (1+i) w := by
      rw [hz', hz, pair_iter_sum]
      change z' 1 + F (z' i) + w = z 1 + F (z i) + F (iter F i w)
      rw [D.add_assoc, D.add_comm (F (z' i)), ← D.add_assoc, h,
          D.add_assoc, D.add_comm (F w), ← ha, ih, ha, D.add_assoc]
    rwa [Nat.add_comm 1 i] at hs

include D in
theorem pair_shift_gen (a b c w : M) : a + w = b + (w + c) ↔ a = b + c := by
  rw [D.add_comm w c, ← D.add_assoc]
  exact ⟨fun h => D.add_right_cancel h, fun h => by rw [h]⟩

theorem local_coboundary_iff {z z' : Nat → M} (hz : D.Local z) (hz' : D.Local z')
    (w : M) : (∀ i, z' i + w = z i + iter D.X i w) ↔ z' 1 = z 1 + D.N w := by
  constructor
  · intro h
    exact (D.pair_shift_gen _ _ _ _).mp (h 1)
  · intro h
    exact D.pair_shift D.X_add hz.2 hz'.2 w ((D.pair_shift_gen _ _ _ _).mpr h)

theorem pair_X_add (i : Nat) (a b : M) :
    iter D.X i (a+b) = iter D.X i a + iter D.X i b := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iter, ih, D.X_add, iter, iter]

theorem global_coboundary_iff {z z' : Nat → Nat → M} (hz : D.Global z) (hz' : D.Global z')
    (w : M) :
    (∀ i j, z' i j + w = z i j + iter D.X i (iter D.Y j w)) ↔
      z' 1 0 = z 1 0 + D.N w ∧ z' 0 1 = z 0 1 + D.T w := by
  constructor
  · intro h
    exact ⟨(D.pair_shift_gen _ _ _ _).mp (h 1 0), (D.pair_shift_gen _ _ _ _).mp (h 0 1)⟩
  · rintro ⟨hx, hy⟩ i j
    have hx' : z' i 0 + w = z i 0 + iter D.X i w :=
      (D.local_coboundary_iff (D.restrict hz) (D.restrict hz') w).mpr hx i
    have hy' : z' 0 j + w = z 0 j + iter D.Y j w :=
      D.pair_shift (z := z 0) (z' := z' 0) D.Y_add (D.pair_y_law hz) (D.pair_y_law hz')
        w ((D.pair_shift_gen _ _ _ _).mpr hy) j
    rw [D.pair_decompose hz', D.pair_decompose hz, D.add_assoc,
        D.add_comm (iter D.X i (z' 0 j)), ← D.add_assoc, hx', D.add_assoc,
        D.add_comm (iter D.X i w), ← D.pair_X_add, hy', D.pair_X_add, D.add_assoc]

theorem pair_YX (i : Nat) (w : M) : D.Y (iter D.X i w) = iter D.X i (D.Y w) :=
  pair_slide D.Y D.X (fun t => (D.XY t).symm) i w

theorem local_action {z : Nat → M} (hz : D.Local z) : D.Local (fun i => D.Y (z i)) := by
  refine ⟨fun i => congrArg D.Y (hz.1 i), ?_⟩
  intro i j
  dsimp only
  rw [hz.2, D.Y_add, D.pair_YX]

theorem fixed_iff {z : Nat → M} (hz : D.Local z) :
    (∃ w, ∀ i, D.Y (z i) + w = z i + iter D.X i w) ↔ ∃ w, D.T (z 1) = D.N w := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨w, D.add_left_cancel ((D.local_coboundary_iff hz (D.local_action hz) w).mp h)⟩
  · rintro ⟨w, h⟩
    refine ⟨w, (D.local_coboundary_iff hz (D.local_action hz) w).mpr ?_⟩
    change z 1 + D.T (z 1) = z 1 + D.N w
    rw [h]

/-- Fixed under the entire second factor, not just its generator. -/
theorem fixed_all_iff {z : Nat → M} (hz : D.Local z) :
    (∀ j, ∃ w, ∀ i, iter D.Y j (z i) + w = z i + iter D.X i w) ↔
      ∃ w, D.T (z 1) = D.N w := by
  constructor
  · intro h
    exact (D.fixed_iff hz).mp (h 1)
  · intro h j
    obtain ⟨w, hw⟩ := (D.fixed_iff hz).mpr h
    induction j with
    | zero =>
      refine ⟨0, fun i => ?_⟩
      have hzero : iter D.X i 0 = 0 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [iter, ih, D.X_zero]
      rw [iter, hzero]
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨w + D.Y a, fun i => ?_⟩
      rw [iter, D.add_comm w, ← D.add_assoc, ← D.Y_add, ha, D.Y_add, D.pair_YX,
          D.add_assoc, D.add_comm (iter D.X i (D.Y a)), ← D.add_assoc, hw,
          D.add_assoc, D.pair_X_add, D.add_comm (iter D.X i w)]

end Fixed.Data

#print axioms Fixed.Data.pair_iter_sum
#print axioms Fixed.Data.pair_slide
#print axioms Fixed.Data.pair_slide_powers
#print axioms Fixed.Data.Local
#print axioms Fixed.Data.Global
#print axioms Fixed.Data.pair_affine
#print axioms Fixed.Data.pair_origin
#print axioms Fixed.Data.pair_uniqueness
#print axioms Fixed.Data.local_ext
#print axioms Fixed.Data.restrict
#print axioms Fixed.Data.pair_y_law
#print axioms Fixed.Data.pair_decompose
#print axioms Fixed.Data.global_ext
#print axioms Fixed.Data.pair_compat
#print axioms Fixed.Data.local_eval
#print axioms Fixed.Data.global_eval
#print axioms Fixed.Data.Local_iff
#print axioms Fixed.Data.pair_affine_comm
#print axioms Fixed.Data.pair_x_period
#print axioms Fixed.Data.pair_y_period
#print axioms Fixed.Data.pairMap
#print axioms Fixed.Data.pair_action
#print axioms Fixed.Data.pair_global
#print axioms Fixed.Data.Global_iff
#print axioms Fixed.Data.lift_iff
#print axioms Fixed.Data.exact_restriction_iff
#print axioms Fixed.Data.pair_shift
#print axioms Fixed.Data.pair_shift_gen
#print axioms Fixed.Data.local_coboundary_iff
#print axioms Fixed.Data.pair_X_add
#print axioms Fixed.Data.global_coboundary_iff
#print axioms Fixed.Data.pair_YX
#print axioms Fixed.Data.local_action
#print axioms Fixed.Data.fixed_iff
#print axioms Fixed.Data.fixed_all_iff

/-!
The periodic presentation used for the crossed maps can equivalently
be read on finite cyclic groups with their modular addition.
-/
namespace Fixed.Data
variable {k M : Type} {n : Nat}

/-- Reduction from exponents to a finite cyclic group. -/
def residue (h : 2 ≤ n) (i : Nat) : Fin n :=
  ⟨i % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) h)⟩

theorem residue_add (h : 2 ≤ n) (i j : Nat) :
    residue h (i+j) = residue h i + residue h j :=
  Fin.ext (Nat.add_mod i j n)

theorem residue_period (h : 2 ≤ n) (i : Nat) : residue h (i+n) = residue h i :=
  Fin.ext (Nat.add_mod_right i n)

theorem residue_val (h : 2 ≤ n) (i : Fin n) : residue h i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem period_reduce (f : Nat → M) (h : ∀ i, f (i+n) = f i) (i : Nat) :
    f (i % n) = f i := by
  have aux (a b : Nat) : f (a+n*b) = f a := by
    induction b with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]
  exact (aux (i%n) (i/n)).symm.trans (congrArg f (Nat.mod_add_div i n))

theorem residue_power (h : 2 ≤ n) (F : M → M) (hp : ∀ w, iter F n w = w)
    (i : Nat) (w : M) : iter F (residue h i).val w = iter F i w := by
  apply period_reduce (n := n) (fun j => iter F j w) _ i
  intro j
  rw [pair_iter_sum, hp]

variable [Zero M] [Add M] [Neg M] (D : Data k M)

def FinLocal (f : Fin D.r → M) : Prop :=
  ∀ i j, f (i+j) = f i + iter D.X i.val (f j)

def FinGlobal (f : Fin D.r → Fin D.s → M) : Prop :=
  ∀ i j a b, f (i+a) (j+b) = f i j + iter D.X i.val (iter D.Y j.val (f a b))

def pullLocal (f : Fin D.r → M) (i : Nat) : M := f (residue D.hr i)

def pullGlobal (f : Fin D.r → Fin D.s → M) (i j : Nat) : M :=
  f (residue D.hr i) (residue D.hs j)

def descendLocal (z : Nat → M) (i : Fin D.r) : M := z i.val

def descendGlobal (z : Nat → Nat → M) (i : Fin D.r) (j : Fin D.s) : M := z i.val j.val

theorem finite_local {z : Nat → M} (hz : D.Local z) : D.FinLocal (D.descendLocal z) := by
  intro i j
  unfold descendLocal
  rw [Fin.val_add, period_reduce z hz.1, hz.2]

theorem finite_global {z : Nat → Nat → M} (hz : D.Global z) :
    D.FinGlobal (D.descendGlobal z) := by
  intro i j a b
  unfold descendGlobal
  rw [Fin.val_add, Fin.val_add, period_reduce z (fun m => funext (hz.1 m)),
      period_reduce _ (hz.2.1 _), hz.2.2]

theorem pull_local (hp : D.Powers) {f : Fin D.r → M} (hf : D.FinLocal f) :
    D.Local (D.pullLocal f) := by
  constructor
  · intro i
    unfold pullLocal
    rw [residue_period]
  · intro i j
    unfold pullLocal
    rw [residue_add, hf, residue_power D.hr D.X (D.X_period hp)]

theorem pull_global (hp : D.Powers) {f : Fin D.r → Fin D.s → M} (hf : D.FinGlobal f) :
    D.Global (D.pullGlobal f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold pullGlobal
    rw [residue_period]
  · intro i j
    unfold pullGlobal
    rw [residue_period]
  · intro i j a b
    unfold pullGlobal
    rw [residue_add, residue_add, hf, residue_power D.hr D.X (D.X_period hp),
        residue_power D.hs D.Y (D.Y_period hp)]

theorem descend_pullLocal (f : Fin D.r → M) : D.descendLocal (D.pullLocal f) = f := by
  funext i
  unfold descendLocal pullLocal
  rw [residue_val]

theorem descend_pullGlobal (f : Fin D.r → Fin D.s → M) :
    D.descendGlobal (D.pullGlobal f) = f := by
  funext i j
  unfold descendGlobal pullGlobal
  rw [residue_val, residue_val]

theorem pull_descendLocal {z : Nat → M} (hz : D.Local z) :
    D.pullLocal (D.descendLocal z) = z :=
  funext (period_reduce z hz.1)

theorem pull_descendGlobal {z : Nat → Nat → M} (hz : D.Global z) :
    D.pullGlobal (D.descendGlobal z) = z := by
  funext i j
  change z (i % D.r) (j % D.s) = z i j
  rw [period_reduce z (fun m => funext (hz.1 m)), period_reduce _ (hz.2.1 _)]

theorem FinLocal_iff (hp : D.Powers) (u : M) :
    (∃ f, D.FinLocal f ∧ f (residue D.hr 1) = u) ↔ D.K u := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact (D.Local_iff hp u).mp ⟨D.pullLocal f, D.pull_local hp hf, h⟩
  · intro hu
    obtain ⟨z, hz, he⟩ := (D.Local_iff hp u).mpr hu
    refine ⟨D.descendLocal z, D.finite_local hz, ?_⟩
    change D.pullLocal (D.descendLocal z) 1 = u
    rw [D.pull_descendLocal hz, he]

theorem FinGlobal_iff (hp : D.Powers) (u v : M) :
    (∃ f, D.FinGlobal f ∧ f (residue D.hr 1) (residue D.hs 0) = u ∧
      f (residue D.hr 0) (residue D.hs 1) = v) ↔ D.K u ∧ D.L v ∧ D.T u = D.N v := by
  constructor
  · rintro ⟨f, hf, hx, hy⟩
    exact (D.Global_iff hp u v).mp ⟨D.pullGlobal f, D.pull_global hp hf, hx, hy⟩
  · intro h
    obtain ⟨z, hz, hx, hy⟩ := (D.Global_iff hp u v).mpr h
    refine ⟨D.descendGlobal z, D.finite_global hz, ?_, ?_⟩
    · change D.pullGlobal (D.descendGlobal z) 1 0 = u
      rw [D.pull_descendGlobal hz, hx]
    · change D.pullGlobal (D.descendGlobal z) 0 1 = v
      rw [D.pull_descendGlobal hz, hy]

theorem finite_action (hp : D.Powers) (i a : Fin D.r) (j b : Fin D.s) (w : M) :
    iter D.X (i+a).val (iter D.Y (j+b).val w) =
      iter D.X i.val (iter D.Y j.val (iter D.X a.val (iter D.Y b.val w))) := by
  rw [Fin.val_add, Fin.val_add]
  change iter D.X (residue D.hr (i.val+a.val)).val
    (iter D.Y (residue D.hs (j.val+b.val)).val w) = _
  rw [residue_power D.hr D.X (D.X_period hp), residue_power D.hs D.Y (D.Y_period hp),
      pair_iter_sum, pair_iter_sum, pair_slide_powers D.X D.Y D.XY a.val j.val]

theorem pull_restrict (g : Fin D.r → Fin D.s → M) :
    D.pullLocal (fun i => g i (residue D.hs 0)) = (fun i => D.pullGlobal g i 0) := rfl

theorem finite_restrict (hp : D.Powers) {g : Fin D.r → Fin D.s → M}
    (hg : D.FinGlobal g) : D.FinLocal (fun i => g i (residue D.hs 0)) := by
  have h : D.Local (D.pullLocal (fun i => g i (residue D.hs 0))) :=
    D.restrict (D.pull_global hp hg)
  simpa only [D.descend_pullLocal] using D.finite_local h

theorem pull_boundary_local (hp : D.Powers) (f f' : Fin D.r → M) (w : M) :
    (∀ i, f i + w = f' i + iter D.X i.val w) ↔
      ∀ i, D.pullLocal f i + w = D.pullLocal f' i + iter D.X i w := by
  constructor
  · intro h i
    simpa only [pullLocal, residue_power D.hr D.X (D.X_period hp)] using h (residue D.hr i)
  · intro h i
    simpa only [pullLocal, residue_val] using h i.val

theorem pull_boundary_global (hp : D.Powers) (g g' : Fin D.r → Fin D.s → M) (w : M) :
    (∀ i j, g i j + w = g' i j + iter D.X i.val (iter D.Y j.val w)) ↔
      ∀ i j, D.pullGlobal g i j + w = D.pullGlobal g' i j + iter D.X i (iter D.Y j w) := by
  constructor
  · intro h i j
    simpa only [pullGlobal, residue_power D.hr D.X (D.X_period hp),
        residue_power D.hs D.Y (D.Y_period hp)] using h (residue D.hr i) (residue D.hs j)
  · intro h i j
    simpa only [pullGlobal, residue_val] using h i.val j.val

theorem pull_fixed (hp : D.Powers) (f : Fin D.r → M) :
    (∀ j : Fin D.s, ∃ w, ∀ i, iter D.Y j.val (f i) + w = f i + iter D.X i.val w) ↔
      ∀ j, ∃ w, ∀ i, iter D.Y j (D.pullLocal f i) + w = D.pullLocal f i + iter D.X i w := by
  constructor
  · intro h j
    obtain ⟨w, hw⟩ := h (residue D.hs j)
    refine ⟨w, fun i => ?_⟩
    simpa only [pullLocal, residue_power D.hr D.X (D.X_period hp),
      residue_power D.hs D.Y (D.Y_period hp)] using hw (residue D.hr i)
  · intro h j
    obtain ⟨w, hw⟩ := h j.val
    refine ⟨w, fun i => ?_⟩
    simpa only [pullLocal, residue_val] using hw i.val

theorem FinLocal_fixed_iff (hp : D.Powers) {f : Fin D.r → M} (hf : D.FinLocal f) :
    (∀ j : Fin D.s, ∃ w, ∀ i, iter D.Y j.val (f i) + w = f i + iter D.X i.val w) ↔
      ∃ w, D.T (f (residue D.hr 1)) = D.N w :=
  (D.pull_fixed hp f).trans (D.fixed_all_iff (D.pull_local hp hf))

theorem FinLocal_lift_iff (hp : D.Powers) {f : Fin D.r → M} (hf : D.FinLocal f) :
    (∃ g, D.FinGlobal g ∧ ∀ i, g i (residue D.hs 0) = f i) ↔
      ∃ v, D.L v ∧ D.T (f (residue D.hr 1)) = D.N v := by
  have h := D.exact_restriction_iff hp (D.pull_local hp hf)
  constructor
  · rintro ⟨g, hg, he⟩
    exact h.mp ⟨D.pullGlobal g, D.pull_global hp hg, fun i => he (residue D.hr i)⟩
  · intro hv
    obtain ⟨g, hg, he⟩ := h.mpr hv
    refine ⟨D.descendGlobal g, D.finite_global hg, fun i => ?_⟩
    change g i.val (0 % D.s) = f i
    rw [Nat.zero_mod, he, pullLocal, residue_val]

/-- The relation defining the cokernel agrees before and after pullback. -/
theorem pull_restriction_relation (hp : D.Powers) (f f' : Fin D.r → M) :
    (∃ g, D.FinGlobal g ∧ ∃ w, ∀ i,
      (f i + -f' i) + w = g i (residue D.hs 0) + iter D.X i.val w) ↔
    (∃ g, D.Global g ∧ ∃ w, ∀ i,
      (D.pullLocal f i + -D.pullLocal f' i) + w = g i 0 + iter D.X i w) := by
  constructor
  · rintro ⟨g, hg, w, h⟩
    exact ⟨D.pullGlobal g, D.pull_global hp hg, w, (D.pull_boundary_local hp
      (fun i => f i + -f' i) (fun i => g i (residue D.hs 0)) w).mp h⟩
  · rintro ⟨g, hg, w, h⟩
    refine ⟨D.descendGlobal g, D.finite_global hg, w, fun i => ?_⟩
    change (f i + -f' i) + w = g i.val (0 % D.s) + iter D.X i.val w
    simpa only [Nat.zero_mod, pullLocal, residue_val] using h i.val

end Fixed.Data

#print axioms Fixed.Data.residue
#print axioms Fixed.Data.residue_add
#print axioms Fixed.Data.residue_period
#print axioms Fixed.Data.residue_val
#print axioms Fixed.Data.period_reduce
#print axioms Fixed.Data.residue_power
#print axioms Fixed.Data.FinLocal
#print axioms Fixed.Data.FinGlobal
#print axioms Fixed.Data.pullLocal
#print axioms Fixed.Data.pullGlobal
#print axioms Fixed.Data.descendLocal
#print axioms Fixed.Data.descendGlobal
#print axioms Fixed.Data.finite_local
#print axioms Fixed.Data.finite_global
#print axioms Fixed.Data.pull_local
#print axioms Fixed.Data.pull_global
#print axioms Fixed.Data.descend_pullLocal
#print axioms Fixed.Data.descend_pullGlobal
#print axioms Fixed.Data.pull_descendLocal
#print axioms Fixed.Data.pull_descendGlobal
#print axioms Fixed.Data.FinLocal_iff
#print axioms Fixed.Data.FinGlobal_iff
#print axioms Fixed.Data.finite_action
#print axioms Fixed.Data.pull_restrict
#print axioms Fixed.Data.finite_restrict
#print axioms Fixed.Data.pull_boundary_local
#print axioms Fixed.Data.pull_boundary_global
#print axioms Fixed.Data.pull_fixed
#print axioms Fixed.Data.FinLocal_fixed_iff
#print axioms Fixed.Data.FinLocal_lift_iff
#print axioms Fixed.Data.pull_restriction_relation

/- The two quotient models for the obstruction, with their actual quotient
   operations. All subspaces are predicates on the original module. -/
namespace Fixed.Data

variable {k M : Type} [Zero M] [Add M] [Neg M] (D : Data k M)

def NM (x : M) : Prop := ∃ w : M, x = D.N w
def NL (x : M) : Prop := ∃ w : M, D.L w ∧ x = D.N w
def TK (x : M) : Prop := ∃ w : M, D.K w ∧ x = D.T w
def A (x : M) : Prop := D.K x ∧ D.NM (D.T x)
def B (x : M) : Prop := D.K x ∧ D.NL (D.T x)
def C (x : M) : Prop := D.TK x ∧ D.NM x
def E (x : M) : Prop := D.TK x ∧ D.NL x

theorem NL_sub_NM {x : M} (h : D.NL x) : D.NM x := by
  obtain ⟨w, _, e⟩ := h
  exact ⟨w, e⟩

theorem NM_sub_B {x : M} (h : D.NM x) : D.B x := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨D.N_K w, D.T w, D.T_L w, (D.NT w).symm⟩

theorem B_sub_A {x : M} (h : D.B x) : D.A x := ⟨h.1, D.NL_sub_NM h.2⟩
theorem E_sub_C {x : M} (h : D.E x) : D.C x := ⟨h.1, D.NL_sub_NM h.2⟩

structure Stable (P : M → Prop) : Prop where
  zero : P 0
  add : ∀ {x y : M}, P x → P y → P (x + y)
  neg : ∀ {x : M}, P x → P (-x)
  act : ∀ (a : k) {x : M}, P x → P (D.act a x)

theorem K_stable : D.Stable D.K := ⟨D.K_zero, D.K_add, D.K_neg, D.K_act⟩

theorem NM_stable : D.Stable D.NM where
  zero := ⟨0, D.N_zero.symm⟩
  add := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, (D.N_add x y).symm⟩
  neg := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, (D.N_neg x).symm⟩
  act := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨D.act a x, (D.N_act a x).symm⟩

theorem NL_stable : D.Stable D.NL where
  zero := ⟨0, D.L_zero, D.N_zero.symm⟩
  add := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, D.L_add hx hy, (D.N_add x y).symm⟩
  neg := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, D.L_neg hx, (D.N_neg x).symm⟩
  act := by
    rintro a _ ⟨x, hx, rfl⟩
    exact ⟨D.act a x, D.L_act a hx, (D.N_act a x).symm⟩

theorem TK_stable : D.Stable D.TK where
  zero := ⟨0, D.K_zero, D.T_zero.symm⟩
  add := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, D.K_add hx hy, (D.T_add x y).symm⟩
  neg := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, D.K_neg hx, (D.T_neg x).symm⟩
  act := by
    rintro a _ ⟨x, hx, rfl⟩
    exact ⟨D.act a x, D.K_act a hx, (D.T_act a x).symm⟩

theorem intersect_stable {U W : M → Prop} (u : D.Stable U) (w : D.Stable W) :
    D.Stable (fun x => U x ∧ W x) where
  zero := ⟨u.zero, w.zero⟩
  add h g := ⟨u.add h.1 g.1, w.add h.2 g.2⟩
  neg h := ⟨u.neg h.1, w.neg h.2⟩
  act a _ h := ⟨u.act a h.1, w.act a h.2⟩

theorem preT_stable {W : M → Prop} (w : D.Stable W) :
    D.Stable (fun x => W (D.T x)) where
  zero := D.T_zero.symm ▸ w.zero
  add := by
    intro x y h g
    rw [D.T_add]
    exact w.add h g
  neg := by
    intro x h
    rw [D.T_neg]
    exact w.neg h
  act := by
    intro a x h
    rw [D.T_act]
    exact w.act a h

theorem A_stable : D.Stable D.A := D.intersect_stable D.K_stable (D.preT_stable D.NM_stable)
theorem B_stable : D.Stable D.B := D.intersect_stable D.K_stable (D.preT_stable D.NL_stable)
theorem C_stable : D.Stable D.C := D.intersect_stable D.TK_stable D.NM_stable
theorem E_stable : D.Stable D.E := D.intersect_stable D.TK_stable D.NL_stable

include D in
theorem sum_diff (x y z w : M) :
    x + y + -(z + w) = (x + -z) + (y + -w) := by
  rw [D.neg_add_neg, D.add_assoc x y, ← D.add_assoc y, D.add_comm y (-z),
    D.add_assoc (-z), D.add_assoc x (-z)]

include D in
theorem diff_chain (x y z : M) : (x + -y) + (y + -z) = x + -z := by
  rw [D.add_assoc, ← D.add_assoc (-y), D.neg_add, D.zero_add]

include D in
theorem diff_add_back (x y : M) : (x + -y) + y = x := by
  rw [D.add_assoc, D.neg_add, D.add_zero]

def modSpace (U : M → Prop) {W : M → Prop} (w : D.Stable W) :
    Setoid {x : M // U x} where
  r x y := W (x.val + -y.val)
  iseqv := by
    constructor
    · intro x
      rw [D.add_neg]
      exact w.zero
    · intro x y h
      have g := w.neg h
      rw [D.neg_add_neg, D.neg_neg, D.add_comm] at g
      exact g
    · intro x y z h g
      have e := w.add h g
      rw [D.diff_chain] at e
      exact e

def qSum {U W : M → Prop} (u : D.Stable U) (w : D.Stable W)
    (v z : Quotient (D.modSpace U w)) : Quotient (D.modSpace U w) :=
  Quotient.liftOn₂ v z
    (fun x y => Quotient.mk (D.modSpace U w) ⟨x.val + y.val, u.add x.property y.property⟩)
    (by
      intro x y x' y' hx hy
      apply Quotient.sound
      change W (x.val + y.val + -(x'.val + y'.val))
      rw [D.sum_diff]
      exact w.add hx hy)

def qAct {U W : M → Prop} (u : D.Stable U) (w : D.Stable W)
    (a : k) (v : Quotient (D.modSpace U w)) : Quotient (D.modSpace U w) :=
  Quotient.liftOn v
    (fun x => Quotient.mk (D.modSpace U w) ⟨D.act a x.val, u.act a x.property⟩)
    (by
      intro x y h
      apply Quotient.sound
      change W (D.act a x.val + -D.act a y.val)
      rw [← D.act_neg, ← D.act_add]
      exact w.act a h)

/- A/B: representatives of fixed local classes modulo representatives
   which lift. The relation with the local quotient is proved below. -/
def Defect : Type := Quotient (D.modSpace D.A D.B_stable)
def Target : Type := Quotient (D.modSpace D.C D.E_stable)

def mkDefect (x : M) (hx : D.A x) : D.Defect :=
  Quotient.mk (D.modSpace D.A D.B_stable) ⟨x, hx⟩

def mkTarget (x : M) (hx : D.C x) : D.Target :=
  Quotient.mk (D.modSpace D.C D.E_stable) ⟨x, hx⟩

theorem mkDefect_eq (x y : M) (hx : D.A x) (hy : D.A y) :
    D.mkDefect x hx = D.mkDefect y hy ↔ D.B (x + -y) :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

theorem mkTarget_eq (x y : M) (hx : D.C x) (hy : D.C y) :
    D.mkTarget x hx = D.mkTarget y hy ↔ D.E (x + -y) :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

theorem mkDefect_surj (v : D.Defect) : ∃ x : M, ∃ h, D.mkDefect x h = v :=
  Quotient.inductionOn v (fun x => ⟨x.val, x.property, rfl⟩)

theorem mkTarget_surj (v : D.Target) : ∃ x : M, ∃ h, D.mkTarget x h = v :=
  Quotient.inductionOn v (fun x => ⟨x.val, x.property, rfl⟩)

def defectAdd (u v : D.Defect) : D.Defect := D.qSum D.A_stable D.B_stable u v
def defectAct (a : k) (u : D.Defect) : D.Defect := D.qAct D.A_stable D.B_stable a u
def targetAdd (u v : D.Target) : D.Target := D.qSum D.C_stable D.E_stable u v
def targetAct (a : k) (u : D.Target) : D.Target := D.qAct D.C_stable D.E_stable a u

theorem mkDefect_add (x y : M) (hx : D.A x) (hy : D.A y) :
    D.defectAdd (D.mkDefect x hx) (D.mkDefect y hy) =
      D.mkDefect (x + y) (D.A_stable.add hx hy) := rfl

theorem mkDefect_act (a : k) (x : M) (hx : D.A x) :
    D.defectAct a (D.mkDefect x hx) = D.mkDefect (D.act a x) (D.A_stable.act a hx) := rfl

theorem T_A {x : M} (h : D.A x) : D.C (D.T x) := ⟨⟨x, h.1, rfl⟩, h.2⟩

/-- The denominator is an intersection, not NL: both elements being
    compared have representatives in TK. -/
theorem T_difference (x y : M) (hx : D.K x) (hy : D.K y) :
    D.B (x + -y) ↔ D.E (D.T x + -D.T y) := by
  have kh := D.K_add hx (D.K_neg hy)
  rw [← D.T_neg, ← D.T_add]
  exact ⟨fun h => ⟨⟨_, kh, rfl⟩, h.2⟩, fun h => ⟨kh, h.2⟩⟩

def quotMap (v : D.Defect) : D.Target :=
  Quotient.liftOn v
    (fun x => D.mkTarget (D.T x.val) (D.T_A x.property))
    (by
      intro x y h
      exact (D.mkTarget_eq _ _ _ _).mpr
        ((D.T_difference x.val y.val x.property.1 y.property.1).mp h))

theorem quotMap_mk (x : M) (hx : D.A x) :
    D.quotMap (D.mkDefect x hx) = D.mkTarget (D.T x) (D.T_A hx) := rfl

theorem quotMap_inj : Function.Injective D.quotMap := by
  intro u v
  obtain ⟨x, hx, rfl⟩ := D.mkDefect_surj u
  obtain ⟨y, hy, rfl⟩ := D.mkDefect_surj v
  rw [D.quotMap_mk, D.quotMap_mk, D.mkTarget_eq, D.mkDefect_eq]
  exact (D.T_difference x y hx.1 hy.1).mpr

theorem quotMap_surj : Function.Surjective D.quotMap := by
  intro v
  obtain ⟨y, hy, rfl⟩ := D.mkTarget_surj v
  obtain ⟨x, hx, e⟩ := hy.1
  subst y
  exact ⟨D.mkDefect x ⟨hx, hy.2⟩, rfl⟩

theorem quotMap_add (u v : D.Defect) :
    D.quotMap (D.defectAdd u v) = D.targetAdd (D.quotMap u) (D.quotMap v) := by
  obtain ⟨x, hx, rfl⟩ := D.mkDefect_surj u
  obtain ⟨y, hy, rfl⟩ := D.mkDefect_surj v
  apply (D.mkTarget_eq (D.T (x + y)) (D.T x + D.T y)
    (D.T_A (D.A_stable.add hx hy)) (D.C_stable.add (D.T_A hx) (D.T_A hy))).mpr
  rw [D.T_add, D.add_neg]
  exact D.E_stable.zero

theorem quotMap_act (a : k) (u : D.Defect) :
    D.quotMap (D.defectAct a u) = D.targetAct a (D.quotMap u) := by
  obtain ⟨x, hx, rfl⟩ := D.mkDefect_surj u
  apply (D.mkTarget_eq (D.T (D.act a x)) (D.act a (D.T x))
    (D.T_A (D.A_stable.act a hx)) (D.C_stable.act a (D.T_A hx))).mpr
  rw [D.T_act, D.add_neg]
  exact D.E_stable.zero

theorem quotMap_inverse :
    ∃ g : D.Target → D.Defect, (∀ u, g (D.quotMap u) = u) ∧
      (∀ v, D.quotMap (g v) = v) ∧
      (∀ v w, g (D.targetAdd v w) = D.defectAdd (g v) (g w)) ∧
      (∀ a v, g (D.targetAct a v) = D.defectAct a (g v)) := by
  let g := fun v => Classical.choose (D.quotMap_surj v)
  have h : ∀ v, D.quotMap (g v) = v := fun v => Classical.choose_spec (D.quotMap_surj v)
  refine ⟨g, fun u => D.quotMap_inj (h (D.quotMap u)), h, ?_, ?_⟩
  · intro v w
    apply D.quotMap_inj
    rw [h, D.quotMap_add, h, h]
  · intro a v
    apply D.quotMap_inj
    rw [h, D.quotMap_act, h]

/- On K/NM, the action of y is induced by 1 + T. Fixedness is
   equality of classes, not equality of the chosen representatives. -/
def LocalH : Type := Quotient (D.modSpace D.K D.NM_stable)

def mkLocal (x : M) (hx : D.K x) : D.LocalH :=
  Quotient.mk (D.modSpace D.K D.NM_stable) ⟨x, hx⟩

theorem mkLocal_eq (x y : M) (hx : D.K x) (hy : D.K y) :
    D.mkLocal x hx = D.mkLocal y hy ↔ D.NM (x + -y) :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

theorem mkLocal_surj (v : D.LocalH) : ∃ x : M, ∃ h, D.mkLocal x h = v :=
  Quotient.inductionOn v (fun x => ⟨x.val, x.property, rfl⟩)

theorem Y_mem_K {x : M} (hx : D.K x) : D.K (D.Y x) := by
  apply D.K_add hx
  unfold K at *
  rw [iterate_commute D.N D.T D.NT, hx, D.T_zero]

def localY (v : D.LocalH) : D.LocalH :=
  Quotient.liftOn v
    (fun x => D.mkLocal (D.Y x.val) (D.Y_mem_K x.property))
    (by
      intro x y h
      have e : D.NM (x.val + -y.val) := h
      apply (D.mkLocal_eq _ _ _ _).mpr
      unfold Y
      rw [D.sum_diff, ← D.T_neg, ← D.T_add]
      exact D.NM_stable.add e (D.NL_sub_NM (D.NM_sub_B e).2))

def classFixed (v : D.LocalH) : Prop := D.localY v = v

def classLifts (v : D.LocalH) : Prop := ∃ x : M, ∃ h : D.B x, D.mkLocal x h.1 = v

theorem fixed_mkLocal_iff (x : M) (hx : D.K x) :
    D.classFixed (D.mkLocal x hx) ↔ D.A x := by
  change D.mkLocal (D.Y x) (D.Y_mem_K hx) = D.mkLocal x hx ↔ D.K x ∧ D.NM (D.T x)
  rw [D.mkLocal_eq, Y, D.add_comm x (D.T x), D.add_assoc, D.add_neg, D.add_zero]
  exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

theorem lifts_mkLocal_iff (x : M) (hx : D.K x) :
    D.classLifts (D.mkLocal x hx) ↔ D.B x := by
  constructor
  · rintro ⟨y, hy, e⟩
    have h := D.NM_sub_B ((D.mkLocal_eq x y hx hy.1).mp e.symm)
    have g := D.B_stable.add h hy
    rwa [D.diff_add_back] at g
  · exact fun h => ⟨x, h, rfl⟩

theorem mkDefect_eq_iff_lifts (x y : M) (hx : D.A x) (hy : D.A y) :
    D.mkDefect x hx = D.mkDefect y hy ↔
      D.classLifts (D.mkLocal (x + -y) (D.K_add hx.1 (D.K_neg hy.1))) := by
  rw [D.mkDefect_eq, D.lifts_mkLocal_iff]

end Fixed.Data
#print axioms Fixed.Data.NM
#print axioms Fixed.Data.NL
#print axioms Fixed.Data.TK
#print axioms Fixed.Data.A
#print axioms Fixed.Data.B
#print axioms Fixed.Data.C
#print axioms Fixed.Data.E
#print axioms Fixed.Data.NL_sub_NM
#print axioms Fixed.Data.NM_sub_B
#print axioms Fixed.Data.B_sub_A
#print axioms Fixed.Data.E_sub_C
#print axioms Fixed.Data.K_stable
#print axioms Fixed.Data.NM_stable
#print axioms Fixed.Data.NL_stable
#print axioms Fixed.Data.TK_stable
#print axioms Fixed.Data.intersect_stable
#print axioms Fixed.Data.preT_stable
#print axioms Fixed.Data.A_stable
#print axioms Fixed.Data.B_stable
#print axioms Fixed.Data.C_stable
#print axioms Fixed.Data.E_stable
#print axioms Fixed.Data.sum_diff
#print axioms Fixed.Data.diff_chain
#print axioms Fixed.Data.diff_add_back
#print axioms Fixed.Data.modSpace
#print axioms Fixed.Data.qSum
#print axioms Fixed.Data.qAct
#print axioms Fixed.Data.Defect
#print axioms Fixed.Data.Target
#print axioms Fixed.Data.mkDefect
#print axioms Fixed.Data.mkTarget
#print axioms Fixed.Data.mkDefect_eq
#print axioms Fixed.Data.mkTarget_eq
#print axioms Fixed.Data.mkDefect_surj
#print axioms Fixed.Data.mkTarget_surj
#print axioms Fixed.Data.defectAdd
#print axioms Fixed.Data.defectAct
#print axioms Fixed.Data.targetAdd
#print axioms Fixed.Data.targetAct
#print axioms Fixed.Data.mkDefect_add
#print axioms Fixed.Data.mkDefect_act
#print axioms Fixed.Data.T_A
#print axioms Fixed.Data.T_difference
#print axioms Fixed.Data.quotMap
#print axioms Fixed.Data.quotMap_mk
#print axioms Fixed.Data.quotMap_inj
#print axioms Fixed.Data.quotMap_surj
#print axioms Fixed.Data.quotMap_add
#print axioms Fixed.Data.quotMap_act
#print axioms Fixed.Data.quotMap_inverse
#print axioms Fixed.Data.LocalH
#print axioms Fixed.Data.mkLocal
#print axioms Fixed.Data.mkLocal_eq
#print axioms Fixed.Data.mkLocal_surj
#print axioms Fixed.Data.Y_mem_K
#print axioms Fixed.Data.localY
#print axioms Fixed.Data.classFixed
#print axioms Fixed.Data.classLifts
#print axioms Fixed.Data.fixed_mkLocal_iff
#print axioms Fixed.Data.lifts_mkLocal_iff
#print axioms Fixed.Data.mkDefect_eq_iff_lifts

/- The global cohomology quotient by pointwise coboundaries. The
   restriction map is defined on classes, not on a selected section. -/
namespace Fixed.Data
variable {k M : Type} [Zero M] [Add M] [Neg M] (D : Data k M)

def globalMod : Setoid {z : Nat → Nat → M // D.Global z} where
  r z z' := ∃ w : M, ∀ i j,
    z.val i j + w = z'.val i j + iter D.X i (iter D.Y j w)
  iseqv := by
    constructor
    · intro z
      refine ⟨0, (D.global_coboundary_iff z.property z.property 0).mpr ?_⟩
      rw [D.N_zero, D.T_zero, D.add_zero, D.add_zero]
      exact ⟨rfl, rfl⟩
    · rintro z z' ⟨w, h⟩
      obtain ⟨h₁, h₂⟩ := (D.global_coboundary_iff z'.property z.property w).mp h
      refine ⟨-w, (D.global_coboundary_iff z.property z'.property (-w)).mpr ?_⟩
      rw [h₁, h₂, D.N_neg, D.T_neg, D.add_assoc, D.add_assoc,
        D.add_neg, D.add_neg, D.add_zero, D.add_zero]
      exact ⟨rfl, rfl⟩
    · rintro z z' z'' ⟨w, h⟩ ⟨u, g⟩
      obtain ⟨h₁, h₂⟩ := (D.global_coboundary_iff z'.property z.property w).mp h
      obtain ⟨g₁, g₂⟩ := (D.global_coboundary_iff z''.property z'.property u).mp g
      refine ⟨u + w, (D.global_coboundary_iff z''.property z.property (u + w)).mpr ?_⟩
      rw [h₁, h₂, g₁, g₂, D.N_add, D.T_add, D.add_assoc, D.add_assoc]
      exact ⟨rfl, rfl⟩

def GlobalH : Type := Quotient D.globalMod

def mkGlobal (z : Nat → Nat → M) (hz : D.Global z) : D.GlobalH :=
  Quotient.mk D.globalMod ⟨z, hz⟩

theorem mkGlobal_eq (z z' : Nat → Nat → M) (hz : D.Global z) (hz' : D.Global z') :
    D.mkGlobal z hz = D.mkGlobal z' hz' ↔
      ∃ w : M, ∀ i j, z i j + w = z' i j + iter D.X i (iter D.Y j w) :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

theorem mkGlobal_surj (g : D.GlobalH) : ∃ z, ∃ h, D.mkGlobal z h = g :=
  Quotient.inductionOn g (fun z => ⟨z.val, z.property, rfl⟩)

def resMap (hp : D.Powers) (g : D.GlobalH) : D.LocalH :=
  Quotient.liftOn g
    (fun z => D.mkLocal (z.val 1 0) (D.local_eval hp (D.restrict z.property)))
    (by
      rintro z z' ⟨w, h⟩
      have e := ((D.global_coboundary_iff z'.property z.property w).mp h).1
      apply (D.mkLocal_eq _ _ _ _).mpr
      refine ⟨w, ?_⟩
      rw [e, D.add_comm (z'.val 1 0), D.add_assoc, D.add_neg, D.add_zero])

theorem resMap_mk (hp : D.Powers) (z : Nat → Nat → M) (hz : D.Global z) :
    D.resMap hp (D.mkGlobal z hz) = D.mkLocal (z 1 0) (D.local_eval hp (D.restrict hz)) := rfl

theorem resMap_image (hp : D.Powers) (v : D.LocalH) :
    (∃ g, D.resMap hp g = v) ↔ D.classLifts v := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨z, hz, rfl⟩ := D.mkGlobal_surj g
    rw [D.resMap_mk, D.lifts_mkLocal_iff]
    exact (D.lift_iff hp (z 1 0)).mp ⟨z, hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, e⟩ := (D.lift_iff hp x).mpr hx
    subst x
    exact ⟨D.mkGlobal z hz, rfl⟩

theorem resMap_fixed (hp : D.Powers) (g : D.GlobalH) : D.classFixed (D.resMap hp g) := by
  obtain ⟨x, hx, e⟩ := (D.resMap_image hp _).mp ⟨g, rfl⟩
  rw [← e, D.fixed_mkLocal_iff]
  exact D.B_sub_A hx

theorem localY_iter_mk (i : Nat) (x : M) (hx : D.K x) :
    ∃ h, iter D.localY i (D.mkLocal x hx) = D.mkLocal (iter D.Y i x) h := by
  induction i with
  | zero => exact ⟨hx, rfl⟩
  | succ i ih =>
    obtain ⟨h, e⟩ := ih
    exact ⟨D.Y_mem_K h, congrArg D.localY e⟩

theorem localY_period (hp : D.Powers) (v : D.LocalH) : iter D.localY D.s v = v := by
  obtain ⟨x, hx, rfl⟩ := D.mkLocal_surj v
  obtain ⟨h, e⟩ := D.localY_iter_mk D.s x hx
  rw [e, D.mkLocal_eq, D.Y_period hp, D.add_neg]
  exact D.NM_stable.zero

theorem classFixed_all (v : D.LocalH) :
    D.classFixed v ↔ ∀ i : Nat, iter D.localY i v = v := by
  constructor
  · intro h i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iter, ih]
      exact h
  · exact fun h => h 1

theorem mkDefect_eq_iff_res (hp : D.Powers) (x y : M) (hx : D.A x) (hy : D.A y) :
    D.mkDefect x hx = D.mkDefect y hy ↔
      ∃ g, D.resMap hp g = D.mkLocal (x + -y) (D.K_add hx.1 (D.K_neg hy.1)) := by
  rw [D.resMap_image, D.mkDefect_eq_iff_lifts]

end Fixed.Data
#print axioms Fixed.Data.globalMod
#print axioms Fixed.Data.GlobalH
#print axioms Fixed.Data.mkGlobal
#print axioms Fixed.Data.mkGlobal_eq
#print axioms Fixed.Data.mkGlobal_surj
#print axioms Fixed.Data.resMap
#print axioms Fixed.Data.resMap_mk
#print axioms Fixed.Data.resMap_image
#print axioms Fixed.Data.resMap_fixed
#print axioms Fixed.Data.localY_iter_mk
#print axioms Fixed.Data.localY_period
#print axioms Fixed.Data.classFixed_all
#print axioms Fixed.Data.mkDefect_eq_iff_res
/-!
The restriction cokernel on actual crossed maps. We form one quotient:
a representative is fixed *in cohomology*, and two representatives agree
when their pointwise difference is a global restriction up to a coboundary.
The equivalence with a quotient of generator values is a theorem below,
not part of this cochain-level definition.
-/
namespace Fixed.Data
variable {k M : Type} [Zero M] [Add M] [Neg M] (D : Data k M)

def FixedCocycle : Type :=
  {z : Nat → M // D.Local z ∧
    ∀ j, ∃ w, ∀ i, iter D.Y j (z i) + w = z i + iter D.X i w}

def resRel (z z' : D.FixedCocycle) : Prop :=
  ∃ g, D.Global g ∧ ∃ w, ∀ i, (z.val i + -z'.val i) + w = g i 0 + iter D.X i w

theorem fixed_value (hp : D.Powers) (z : D.FixedCocycle) : D.A (z.val 1) :=
  ⟨D.local_eval hp z.property.1, (D.fixed_all_iff z.property.1).mp z.property.2⟩

theorem fixed_value_onto (hp : D.Powers) (x : M) (h : D.A x) :
    ∃ z : D.FixedCocycle, z.val 1 = x := by
  obtain ⟨z, hz, rfl⟩ := (D.Local_iff hp x).mpr h.1
  exact ⟨⟨z, hz, (D.fixed_all_iff hz).mpr h.2⟩, rfl⟩

theorem crossed_sum {z z' : Nat → M} (hz : D.Local z) (hz' : D.Local z') :
    D.Local (fun i => z i + z' i) := by
  constructor
  · intro i
    dsimp only
    rw [hz.1, hz'.1]
  · intro i j
    dsimp only
    rw [hz.2, hz'.2, D.pair_X_add, D.add_swap]

theorem crossed_neg {z : Nat → M} (hz : D.Local z) : D.Local (fun i => -z i) := by
  have hn (a : M) : D.X (-a) = -D.X a := by rw [X, D.N_neg, X, D.neg_add_neg]
  refine ⟨fun i => congrArg Neg.neg (hz.1 i), ?_⟩
  intro i j
  dsimp only
  rw [hz.2, D.neg_add_neg, iterate_commute D.X Neg.neg hn]

theorem crossed_scalar (a : k) {z : Nat → M} (hz : D.Local z) :
    D.Local (fun i => D.act a (z i)) := by
  have ha (x : M) : D.X (D.act a x) = D.act a (D.X x) := by rw [X, D.N_act, X, D.act_add]
  refine ⟨fun i => congrArg (D.act a) (hz.1 i), ?_⟩
  intro i j
  dsimp only
  rw [hz.2, D.act_add, iterate_commute D.X (D.act a) ha]

/-- Equivalence with the preimage of the restriction image in K.
In fact one can achieve equality of crossed maps after changing the lift. -/
theorem resRel_iff (hp : D.Powers) (z z' : D.FixedCocycle) :
    D.resRel z z' ↔ D.B (z.val 1 + -z'.val 1) := by
  have hloc := D.crossed_sum z.property.1 (D.crossed_neg z'.property.1)
  constructor
  · rintro ⟨g, hg, w, hw⟩
    have he : z.val 1 + -z'.val 1 = g 1 0 + D.N w :=
      (D.local_coboundary_iff (D.restrict hg) hloc w).mp hw
    rw [he]
    exact D.B_stable.add ((D.lift_iff hp _).mp ⟨g, hg, rfl⟩) (D.NM_sub_B ⟨w, rfl⟩)
  · intro h
    obtain ⟨g, hg, he⟩ := (D.lift_iff hp _).mpr h
    refine ⟨g, hg, 0, (D.local_coboundary_iff (D.restrict hg) hloc 0).mpr ?_⟩
    change z.val 1 + -z'.val 1 = g 1 0 + D.N 0
    rw [D.N_zero, D.add_zero, he]

theorem resRel_exact (hp : D.Powers) (z z' : D.FixedCocycle) :
    D.resRel z z' ↔ ∃ g, D.Global g ∧ ∀ i, g i 0 = z.val i + -z'.val i := by
  rw [D.resRel_iff hp]
  constructor
  · intro h
    obtain ⟨g, hg, he⟩ := (D.lift_iff hp _).mpr h
    have hloc := D.crossed_sum z.property.1 (D.crossed_neg z'.property.1)
    exact ⟨g, hg, congrFun (D.local_ext (D.restrict hg) hloc he)⟩
  · rintro ⟨g, hg, he⟩
    exact (D.lift_iff hp _).mp ⟨g, hg, he 1⟩

def evalDefect (hp : D.Powers) (z : D.FixedCocycle) : D.Defect :=
  D.mkDefect (z.val 1) (D.fixed_value hp z)

theorem evalDefect_eq (hp : D.Powers) (z z' : D.FixedCocycle) :
    D.evalDefect hp z = D.evalDefect hp z' ↔ D.resRel z z' := by
  rw [evalDefect, evalDefect, D.mkDefect_eq, D.resRel_iff hp]

def resSetoid (hp : D.Powers) : Setoid D.FixedCocycle where
  r := D.resRel
  iseqv := by
    constructor
    · exact fun z => (D.evalDefect_eq hp z z).mp rfl
    · intro z z' h
      exact (D.evalDefect_eq hp z' z).mp ((D.evalDefect_eq hp z z').mpr h).symm
    · intro z z' z'' h h'
      exact (D.evalDefect_eq hp z z'').mp
        (((D.evalDefect_eq hp z z').mpr h).trans ((D.evalDefect_eq hp z' z'').mpr h'))

def Coker (hp : D.Powers) : Type := Quotient (D.resSetoid hp)

def mkCoker (hp : D.Powers) (z : D.FixedCocycle) : D.Coker hp :=
  Quotient.mk (D.resSetoid hp) z

theorem mkCoker_eq (hp : D.Powers) (z z' : D.FixedCocycle) :
    D.mkCoker hp z = D.mkCoker hp z' ↔ D.resRel z z' :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

theorem mkCoker_surj (hp : D.Powers) (v : D.Coker hp) :
    ∃ z : D.FixedCocycle, D.mkCoker hp z = v :=
  Quotient.inductionOn v (fun z => ⟨z, rfl⟩)

def toDefect (hp : D.Powers) (v : D.Coker hp) : D.Defect :=
  Quotient.liftOn v (D.evalDefect hp) (fun z z' h => (D.evalDefect_eq hp z z').mpr h)

theorem toDefect_injective (hp : D.Powers) : Function.Injective (D.toDefect hp) := by
  intro v w
  obtain ⟨z, rfl⟩ := D.mkCoker_surj hp v
  obtain ⟨z', rfl⟩ := D.mkCoker_surj hp w
  exact fun h => (D.mkCoker_eq hp z z').mpr ((D.evalDefect_eq hp z z').mp h)

theorem toDefect_surjective (hp : D.Powers) : Function.Surjective (D.toDefect hp) := by
  intro v
  obtain ⟨x, hx, rfl⟩ := D.mkDefect_surj v
  obtain ⟨z, rfl⟩ := D.fixed_value_onto hp x hx
  exact ⟨D.mkCoker hp z, rfl⟩

/-- Pointwise operations, before descent to the quotient. -/
def fixedSum (hp : D.Powers) (z z' : D.FixedCocycle) : D.FixedCocycle :=
  let h := D.crossed_sum z.property.1 z'.property.1
  ⟨fun i => z.val i + z'.val i, h, (D.fixed_all_iff h).mpr
    (D.A_stable.add (D.fixed_value hp z) (D.fixed_value hp z')).2⟩

def fixedScalar (hp : D.Powers) (a : k) (z : D.FixedCocycle) : D.FixedCocycle :=
  let h := D.crossed_scalar a z.property.1
  ⟨fun i => D.act a (z.val i), h, (D.fixed_all_iff h).mpr
    (D.A_stable.act a (D.fixed_value hp z)).2⟩

def cokerAdd (hp : D.Powers) (v w : D.Coker hp) : D.Coker hp :=
  Quotient.liftOn₂ v w
    (fun z z' => D.mkCoker hp (D.fixedSum hp z z'))
    (by
      intro a b a' b' ha hb
      apply (D.mkCoker_eq hp _ _).mpr
      apply (D.evalDefect_eq hp _ _).mp
      change D.defectAdd (D.evalDefect hp a) (D.evalDefect hp b) =
        D.defectAdd (D.evalDefect hp a') (D.evalDefect hp b')
      rw [(D.evalDefect_eq hp a a').mpr ha, (D.evalDefect_eq hp b b').mpr hb])

def cokerAct (hp : D.Powers) (a : k) (v : D.Coker hp) : D.Coker hp :=
  Quotient.liftOn v
    (fun z => D.mkCoker hp (D.fixedScalar hp a z))
    (by
      intro z z' h
      apply (D.mkCoker_eq hp _ _).mpr
      apply (D.evalDefect_eq hp _ _).mp
      exact congrArg (D.defectAct a) ((D.evalDefect_eq hp z z').mpr h))

theorem toDefect_add (hp : D.Powers) (v w : D.Coker hp) :
    D.toDefect hp (D.cokerAdd hp v w) = D.defectAdd (D.toDefect hp v) (D.toDefect hp w) := by
  obtain ⟨z, rfl⟩ := D.mkCoker_surj hp v
  obtain ⟨z', rfl⟩ := D.mkCoker_surj hp w
  rfl

theorem toDefect_act (hp : D.Powers) (a : k) (v : D.Coker hp) :
    D.toDefect hp (D.cokerAct hp a v) = D.defectAct a (D.toDefect hp v) := by
  obtain ⟨z, rfl⟩ := D.mkCoker_surj hp v
  rfl

/-- The canonical map from the cochain cokernel into (TK ∩ NM)/(TK ∩ NL). -/
def obstruction (hp : D.Powers) (v : D.Coker hp) : D.Target :=
  D.quotMap (D.toDefect hp v)

theorem obstruction_formula (hp : D.Powers) (z : D.FixedCocycle) :
    D.obstruction hp (D.mkCoker hp z) =
      D.mkTarget (D.T (z.val 1)) (D.T_A (D.fixed_value hp z)) := rfl

theorem obstruction_injective (hp : D.Powers) : Function.Injective (D.obstruction hp) := by
  intro x y h
  exact D.toDefect_injective hp (D.quotMap_inj h)

theorem obstruction_surjective (hp : D.Powers) : Function.Surjective (D.obstruction hp) := by
  intro y
  obtain ⟨v, rfl⟩ := D.quotMap_surj y
  obtain ⟨u, rfl⟩ := D.toDefect_surjective hp v
  exact ⟨u, rfl⟩

theorem obstruction_add (hp : D.Powers) (v w : D.Coker hp) :
    D.obstruction hp (D.cokerAdd hp v w) = D.targetAdd (D.obstruction hp v) (D.obstruction hp w) := by
  unfold obstruction
  rw [D.toDefect_add, D.quotMap_add]

theorem obstruction_act (hp : D.Powers) (a : k) (v : D.Coker hp) :
    D.obstruction hp (D.cokerAct hp a v) = D.targetAct a (D.obstruction hp v) := by
  unfold obstruction
  rw [D.toDefect_act, D.quotMap_act]

/-- The two-sided inverse preserves the operations as well. The forward
map is defined on the quotient by a formula, with no choice of a lift. -/
theorem restriction_cokernel_iso (hp : D.Powers) :
    (∀ z, D.obstruction hp (D.mkCoker hp z) =
      D.mkTarget (D.T (z.val 1)) (D.T_A (D.fixed_value hp z))) ∧
    (∀ v w, D.obstruction hp (D.cokerAdd hp v w) =
      D.targetAdd (D.obstruction hp v) (D.obstruction hp w)) ∧
    (∀ a v, D.obstruction hp (D.cokerAct hp a v) = D.targetAct a (D.obstruction hp v)) ∧
    ∃ g : D.Target → D.Coker hp, (∀ v, g (D.obstruction hp v) = v) ∧
      (∀ y, D.obstruction hp (g y) = y) ∧
      (∀ y z, g (D.targetAdd y z) = D.cokerAdd hp (g y) (g z)) ∧
      (∀ a y, g (D.targetAct a y) = D.cokerAct hp a (g y)) := by
  let g := fun y => Classical.choose (D.obstruction_surjective hp y)
  have h : ∀ y, D.obstruction hp (g y) = y := fun y => Classical.choose_spec (D.obstruction_surjective hp y)
  refine ⟨D.obstruction_formula hp, D.obstruction_add hp, D.obstruction_act hp,
    g, fun v => D.obstruction_injective hp (h _), h, ?_, ?_⟩
  · intro y z
    apply D.obstruction_injective hp
    rw [h, D.obstruction_add, h, h]
  · intro a y
    apply D.obstruction_injective hp
    rw [h, D.obstruction_act, h]

/-- Identification of local cohomology: evaluation at 1 induces exactly
the equivalence relation given by pointwise coboundaries. -/
theorem localClass_eq (hp : D.Powers) {z z' : Nat → M}
    (hz : D.Local z) (hz' : D.Local z') :
    D.mkLocal (z 1) (D.local_eval hp hz) = D.mkLocal (z' 1) (D.local_eval hp hz') ↔
      ∃ w, ∀ i, z i + w = z' i + iter D.X i w := by
  rw [D.mkLocal_eq]
  constructor
  · rintro ⟨w, h⟩
    refine ⟨w, (D.local_coboundary_iff hz' hz w).mpr ?_⟩
    rw [← h, D.add_comm (z' 1), D.diff_add_back]
  · rintro ⟨w, h⟩
    refine ⟨w, ?_⟩
    rw [(D.local_coboundary_iff hz' hz w).mp h, D.add_comm (z' 1), D.add_assoc,
      D.add_neg, D.add_zero]

theorem localClass_onto (hp : D.Powers) (v : D.LocalH) :
    ∃ z, ∃ hz : D.Local z, D.mkLocal (z 1) (D.local_eval hp hz) = v := by
  obtain ⟨x, hx, rfl⟩ := D.mkLocal_surj v
  obtain ⟨z, hz, rfl⟩ := (D.Local_iff hp x).mpr hx
  exact ⟨z, hz, rfl⟩

def fixedClass (hp : D.Powers) (z : D.FixedCocycle) : D.LocalH :=
  D.mkLocal (z.val 1) (D.fixed_value hp z).1

theorem fixedClass_range (hp : D.Powers) (v : D.LocalH) :
    (∃ z, D.fixedClass hp z = v) ↔ ∀ i : Nat, iter D.localY i v = v := by
  rw [← D.classFixed_all]
  constructor
  · rintro ⟨z, rfl⟩
    exact (D.fixed_mkLocal_iff _ _).mpr (D.fixed_value hp z)
  · intro h
    obtain ⟨x, hx, rfl⟩ := D.mkLocal_surj v
    obtain ⟨z, rfl⟩ := D.fixed_value_onto hp x ((D.fixed_mkLocal_iff x hx).mp h)
    exact ⟨z, rfl⟩

def localDiff (v w : D.LocalH) : D.LocalH :=
  Quotient.liftOn₂ v w
    (fun x y => D.mkLocal (x.val + -y.val) (D.K_add x.property (D.K_neg y.property)))
    (by
      intro x y x' y' hx hy
      apply (D.mkLocal_eq _ _ _ _).mpr
      rw [D.sum_diff, ← D.neg_add_neg]
      exact D.NM_stable.add hx (D.NM_stable.neg hy))

/-- The resulting equivalence relation on fixed local classes is exactly
congruence modulo the image of the global cohomology restriction map. -/
theorem mkCoker_eq_iff_res (hp : D.Powers) (z z' : D.FixedCocycle) :
    D.mkCoker hp z = D.mkCoker hp z' ↔
      ∃ g : D.GlobalH, D.resMap hp g = D.localDiff (D.fixedClass hp z) (D.fixedClass hp z') := by
  rw [D.mkCoker_eq hp, ← D.evalDefect_eq hp]
  exact D.mkDefect_eq_iff_res hp _ _ (D.fixed_value hp z) (D.fixed_value hp z')

theorem obstruction_zero_iff (hp : D.Powers) (z : D.FixedCocycle) :
    D.obstruction hp (D.mkCoker hp z) = D.mkTarget 0 D.C_stable.zero ↔
      ∃ g : D.GlobalH, D.resMap hp g = D.fixedClass hp z := by
  rw [D.obstruction_formula, D.mkTarget_eq, D.resMap_image, fixedClass,
    D.lifts_mkLocal_iff, D.neg_zero, D.add_zero]
  exact ⟨fun h => ⟨(D.fixed_value hp z).1, h.2⟩,
    fun h => ⟨(D.T_A (D.fixed_value hp z)).1, h.2⟩⟩

end Fixed.Data

#print axioms Fixed.Data.FixedCocycle
#print axioms Fixed.Data.resRel
#print axioms Fixed.Data.fixed_value
#print axioms Fixed.Data.fixed_value_onto
#print axioms Fixed.Data.crossed_sum
#print axioms Fixed.Data.crossed_neg
#print axioms Fixed.Data.crossed_scalar
#print axioms Fixed.Data.resRel_iff
#print axioms Fixed.Data.resRel_exact
#print axioms Fixed.Data.evalDefect
#print axioms Fixed.Data.evalDefect_eq
#print axioms Fixed.Data.resSetoid
#print axioms Fixed.Data.Coker
#print axioms Fixed.Data.mkCoker
#print axioms Fixed.Data.mkCoker_eq
#print axioms Fixed.Data.mkCoker_surj
#print axioms Fixed.Data.toDefect
#print axioms Fixed.Data.toDefect_injective
#print axioms Fixed.Data.toDefect_surjective
#print axioms Fixed.Data.fixedSum
#print axioms Fixed.Data.fixedScalar
#print axioms Fixed.Data.cokerAdd
#print axioms Fixed.Data.cokerAct
#print axioms Fixed.Data.toDefect_add
#print axioms Fixed.Data.toDefect_act
#print axioms Fixed.Data.obstruction
#print axioms Fixed.Data.obstruction_formula
#print axioms Fixed.Data.obstruction_injective
#print axioms Fixed.Data.obstruction_surjective
#print axioms Fixed.Data.obstruction_add
#print axioms Fixed.Data.obstruction_act
#print axioms Fixed.Data.restriction_cokernel_iso
#print axioms Fixed.Data.localClass_eq
#print axioms Fixed.Data.localClass_onto
#print axioms Fixed.Data.fixedClass
#print axioms Fixed.Data.fixedClass_range
#print axioms Fixed.Data.localDiff
#print axioms Fixed.Data.mkCoker_eq_iff_res
#print axioms Fixed.Data.obstruction_zero_iff


/-! Bridge the actual quotient A/B to the independent-chain theorems.
Here scalar addition/multiplication are not needed: the zero scalar and
the fact that it annihilates vectors are the only additional inputs. -/
namespace Connect326

variable {k M : Type} [Zero M] [Add M] [Neg M] (D : Fixed.Data k M)

def space (z : k) (hz : ∀ x, D.act z x = 0) : Chains.Space k M where
  zeroK := z
  zero := 0
  add := (· + ·)
  smul := D.act
  addZero := D.add_zero
  zeroAdd := D.zero_add
  zeroSmul := hz

def nMap (z : k) (hz : ∀ x, D.act z x = 0) : Chains.Linear (space D z hz) where
  toFun := D.N
  mapZero := D.N_zero
  mapAdd := D.N_add
  mapSmul := D.N_act

def tMap (z : k) (hz : ∀ x, D.act z x = 0) : Chains.Linear (space D z hz) where
  toFun := D.T
  mapZero := D.T_zero
  mapAdd := D.T_add
  mapSmul := D.T_act

theorem t_power (z : k) (hz : ∀ x, D.act z x = 0) (n : Nat) (x : M) :
    Chains.power (space D z hz) (tMap D z hz) n x = Fixed.iter D.T n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Chains.power, Fixed.iter, ih]
    rfl

def quotientCombine {I : Type} (a : I → k) (q : I → D.Defect) : List I → D.Defect
  | [] => D.mkDefect 0 D.A_stable.zero
  | j :: js => D.defectAdd (D.defectAct (a j) (q j)) (quotientCombine a q js)

/-- Independence in the actual quotient, using one occurrence of each
    finite index and the induced scalar/addition operations. -/
def Independent (z : k) (d : Nat) (q : Fin d → D.Defect) : Prop :=
  ∀ a : Fin d → k,
    quotientCombine D a q (List.finRange d) = D.mkDefect 0 D.A_stable.zero →
    ∀ j, a j = z

theorem combine_stable (z : k) (hz : ∀ x, D.act z x = 0)
    {P : M → Prop} (hP : D.Stable P) {I : Type}
    (a : I → k) (u : I → M) (hu : ∀ j, P (u j)) (js : List I) :
    P (Chains.combine (space D z hz) a u js) := by
  induction js with
  | nil => exact hP.zero
  | cons j js ih => exact hP.add (hP.act (a j) (hu j)) ih

theorem combine_mkDefect (z : k) (hz : ∀ x, D.act z x = 0) {I : Type}
    (a : I → k) (u : I → M) (hu : ∀ j, D.A (u j)) (q : I → D.Defect)
    (hq : ∀ j, D.mkDefect (u j) (hu j) = q j) (js : List I) :
    quotientCombine D a q js =
      D.mkDefect (Chains.combine (space D z hz) a u js)
        (combine_stable D z hz D.A_stable a u hu js) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [quotientCombine, ← hq j, ih, D.mkDefect_act, D.mkDefect_add]
    rfl

/-- Representatives in the numerator A, and their witnesses in NM.
    No assumption that the witnesses belong to L is made. -/
structure LiftFamily (d : Nat) (q : Fin d → D.Defect) where
  u : Fin d → M
  v : Fin d → M
  admissible : ∀ j, D.A (u j)
  repr : ∀ j, D.mkDefect (u j) (admissible j) = q j
  linked : ∀ j, D.N (v j) = D.T (u j)

theorem existsLiftFamily (d : Nat) (q : Fin d → D.Defect) :
    Nonempty (LiftFamily D d q) := by
  let u := fun j => Classical.choose (D.mkDefect_surj (q j))
  have hu : ∀ j, ∃ h : D.A (u j), D.mkDefect (u j) h = q j :=
    fun j => Classical.choose_spec (D.mkDefect_surj (q j))
  have hA : ∀ j, D.A (u j) := fun j => Exists.elim (hu j) (fun h _ => h)
  have hq : ∀ j, D.mkDefect (u j) (hA j) = q j := by
    intro j
    obtain ⟨_, h⟩ := hu j
    exact h
  let v := fun j => Classical.choose (hA j).2
  have hv : ∀ j, D.T (u j) = D.N (v j) :=
    fun j => Classical.choose_spec (hA j).2
  exact ⟨⟨u, v, hA, hq, fun j => (hv j).symm⟩⟩

theorem toChains (z : k) (hz : ∀ x, D.act z x = 0)
    (d : Nat) (q : Fin d → D.Defect) (hq : Independent D z d q)
    (R : LiftFamily D d q) :
    Chains.DefectIndependent (space D z hz) (nMap D z hz) (tMap D z hz)
      (D.s - 1) (List.finRange d) R.u := by
  intro a w hw hN
  apply hq a
  let uSum := Chains.combine (space D z hz) a R.u (List.finRange d)
  have hA : D.A uSum :=
    combine_stable D z hz D.A_stable a R.u R.admissible (List.finRange d)
  have hL : D.L w := by
    unfold Fixed.Data.L
    rw [← t_power D z hz]
    exact hw
  have hT : D.T uSum = D.N w := by
    change (tMap D z hz).toFun uSum = (nMap D z hz).toFun w
    rw [show (tMap D z hz).toFun uSum =
        Chains.combine (space D z hz) a (fun j => D.T (R.u j)) (List.finRange d) from
      Chains.combineMap _ _ _ _ _]
    exact hN.symm
  rw [combine_mkDefect D z hz a R.u R.admissible q R.repr]
  apply (D.mkDefect_eq _ _ hA D.A_stable.zero).mpr
  rw [D.neg_zero, D.add_zero]
  exact ⟨hA.1, w, hL, hT⟩

/-- Every independent actual defect family admits representatives
    satisfying the premise of the earlier chain formalization. -/
theorem independently_represented (z : k) (hz : ∀ x, D.act z x = 0)
    (d : Nat) (q : Fin d → D.Defect) (hq : Independent D z d q) :
    ∃ R : LiftFamily D d q,
      Chains.DefectIndependent (space D z hz) (nMap D z hz) (tMap D z hz)
        (D.s - 1) (List.finRange d) R.u := by
  obtain ⟨R⟩ := existsLiftFamily D d q
  exact ⟨R, toChains D z hz d q hq R⟩

/-- The tops of the T-chains of lifted representatives are independent. -/
theorem tops_independent (z : k) (hz : ∀ x, D.act z x = 0)
    (d : Nat) (q : Fin d → D.Defect) (hq : Independent D z d q)
    (R : LiftFamily D d q) (a : Fin d → k)
    (ha : Chains.combine (space D z hz) a (fun j => Fixed.iter D.T (D.s - 1) (R.v j))
      (List.finRange d) = 0) : ∀ j, a j = z := by
  apply Chains.topIndependent (space D z hz) (nMap D z hz) (tMap D z hz)
    (D.s - 1) (List.finRange d) R.u R.v (toChains D z hz d q hq R) R.linked a
  change (Chains.powerMap (space D z hz) (tMap D z hz) (D.s - 1)).toFun _ = 0
  rw [Chains.combineMap]
  simpa only [Chains.powerMap, t_power] using ha

/-- Finite-matrix independence of all powers of the witness generators. -/
theorem finiteMatrix (z : k) (hz : ∀ x, D.act z x = 0)
    (d : Nat) (q : Fin d → D.Defect) (hq : Independent D z d q)
    (R : LiftFamily D d q) (a : Fin D.s → Fin d → k)
    (ha : Chains.vectorSum (space D z hz) (tMap D z hz) (List.finRange d) R.v
      (Chains.extendFinite (space D z hz) a) 0 D.s = 0) : ∀ i j, a i j = z := by
  exact Chains.finiteMatrix (space D z hz) (nMap D z hz) (tMap D z hz)
    D.s d R.u R.v (toChains D z hz d q hq R) R.linked
    (fun x => (t_power D z hz D.s x).trans (D.tNil x)) a ha

/-- For the exceptional square-zero case, the two image blocks
    T u_j and T v_j together are independent. -/
theorem squareImages (z : k) (hz : ∀ x, D.act z x = 0)
    (d : Nat) (q : Fin d → D.Defect) (hq : Independent D z d q)
    (R : LiftFamily D d q) (hr : D.r = 2) (hs : D.s = 2)
    (a b : Fin d → k)
    (ha : Chains.combine (space D z hz) a (fun j => D.T (R.u j)) (List.finRange d) +
      Chains.combine (space D z hz) b (fun j => D.T (R.v j)) (List.finRange d) = 0) :
    (∀ j, a j = z) ∧ (∀ j, b j = z) := by
  have h := toChains D z hz d q hq R
  rw [hs] at h
  have hNu : ∀ j, D.N (R.u j) = 0 := by
    intro j
    have hK := (R.admissible j).1
    unfold Fixed.Data.K at hK
    rw [hr] at hK
    exact hK
  exact Chains.squareImages (space D z hz) (nMap D z hz) (tMap D z hz)
    (List.finRange d) R.u R.v h R.linked hNu D.act_zero a b ha

/-- All four vector blocks are independent in the exceptional case. -/
theorem finiteSquares (z : k) (hz : ∀ x, D.act z x = 0)
    (d : Nat) (q : Fin d → D.Defect) (hq : Independent D z d q)
    (R : LiftFamily D d q) (hr : D.r = 2) (hs : D.s = 2)
    (a b c e : Fin d → k)
    (ha : (Chains.combine (space D z hz) a R.u (List.finRange d) +
       Chains.combine (space D z hz) b R.v (List.finRange d)) +
      (Chains.combine (space D z hz) c (fun j => D.T (R.u j)) (List.finRange d) +
       Chains.combine (space D z hz) e (fun j => D.T (R.v j)) (List.finRange d)) = 0) :
    (∀ j, a j = z) ∧ (∀ j, b j = z) ∧ (∀ j, c j = z) ∧ (∀ j, e j = z) := by
  have h := toChains D z hz d q hq R
  rw [hs] at h
  have hNu : ∀ j, D.N (R.u j) = 0 := by
    intro j
    have hK := (R.admissible j).1
    unfold Fixed.Data.K at hK
    rw [hr] at hK
    exact hK
  have hT : ∀ x, D.T (D.T x) = 0 := by
    intro x
    have hn := D.tNil x
    rw [hs] at hn
    exact hn
  exact Chains.finiteSquares (space D z hz) (nMap D z hz) (tMap D z hz)
    d R.u R.v h R.linked hNu hT D.act_zero a b c e ha

end Connect326

#print axioms Connect326.space
#print axioms Connect326.nMap
#print axioms Connect326.tMap
#print axioms Connect326.t_power
#print axioms Connect326.quotientCombine
#print axioms Connect326.Independent
#print axioms Connect326.combine_stable
#print axioms Connect326.combine_mkDefect
#print axioms Connect326.existsLiftFamily
#print axioms Connect326.toChains
#print axioms Connect326.independently_represented
#print axioms Connect326.tops_independent
#print axioms Connect326.finiteMatrix
#print axioms Connect326.squareImages
#print axioms Connect326.finiteSquares

/-! The canonical formula on finite-domain representatives. -/
namespace Fixed.Data
variable {k M : Type} [Zero M] [Add M] [Neg M] (D : Data k M)

def FinFixed : Type :=
  {f : Fin D.r → M // D.FinLocal f ∧
    ∀ j : Fin D.s, ∃ w, ∀ i, iter D.Y j.val (f i) + w = f i + iter D.X i.val w}

def pullFixed (hp : D.Powers) (f : D.FinFixed) : D.FixedCocycle :=
  ⟨D.pullLocal f.val, D.pull_local hp f.property.1, (D.pull_fixed hp f.val).mp f.property.2⟩

/-- The canonical formula on finite representatives is surjective;
    its fibers are exactly the restriction-cokernel relation. -/
theorem finite_target (hp : D.Powers) :
    ∃ F : D.FinFixed → D.Target, Function.Surjective F ∧
      (∀ f, F f = D.mkTarget (D.T (f.val (residue D.hr 1)))
        (D.T_A (D.fixed_value hp (D.pullFixed hp f)))) ∧
      ∀ f f', F f = F f' ↔ ∃ g, D.FinGlobal g ∧ ∃ w, ∀ i,
        f.val i + -f'.val i + w = g i (residue D.hs 0) + iter D.X i.val w := by
  refine ⟨fun f => D.obstruction hp (D.mkCoker hp (D.pullFixed hp f)), ?_, fun _ => rfl, ?_⟩
  · intro v
    obtain ⟨q, rfl⟩ := D.obstruction_surjective hp v
    obtain ⟨z, rfl⟩ := D.mkCoker_surj hp q
    have hz := D.pull_descendLocal z.property.1
    have hf : ∀ j : Fin D.s, ∃ w, ∀ i,
        iter D.Y j.val (D.descendLocal z.val i) + w = D.descendLocal z.val i + iter D.X i.val w := by
      rw [D.pull_fixed hp, hz]
      exact z.property.2
    let f : D.FinFixed := ⟨D.descendLocal z.val, D.finite_local z.property.1, hf⟩
    have he : D.pullFixed hp f = z := Subtype.ext hz
    exact ⟨f, congrArg (fun x => D.obstruction hp (D.mkCoker hp x)) he⟩
  · intro f f'
    rw [D.pull_restriction_relation hp]
    constructor
    · intro h
      exact (D.mkCoker_eq hp _ _).mp (D.obstruction_injective hp h)
    · intro h
      exact congrArg (D.obstruction hp) ((D.mkCoker_eq hp _ _).mpr h)

end Fixed.Data

#print axioms Fixed.Data.FinFixed
#print axioms Fixed.Data.pullFixed
#print axioms Fixed.Data.finite_target
/-!
Loss formula before taking dimensions. The middle space is NM/NL.
Its kernel description under N identifies it with M/(L+ker N);
the two lost spaces are exposed separately, including the criterion
that both vanish. No dimension arithmetic is assumed here.
-/
namespace Fixed.Data
variable {k M : Type} [Zero M] [Add M] [Neg M] (D : Data k M)

/-- NL + (TK ∩ NM), expressed by a difference to a representative. -/
def Gap (x : M) : Prop := ∃ c, D.C c ∧ D.NL (x + -c)

theorem NL_in_Gap {x : M} (h : D.NL x) : D.Gap x := by
  refine ⟨0, D.C_stable.zero, ?_⟩
  rwa [D.neg_zero, D.add_zero]

theorem Gap_stable : D.Stable D.Gap where
  zero := D.NL_in_Gap D.NL_stable.zero
  add := by
    rintro x y ⟨c, hc, e⟩ ⟨d, hd, f⟩
    refine ⟨c + d, D.C_stable.add hc hd, ?_⟩
    rw [D.sum_diff]
    exact D.NL_stable.add e f
  neg := by
    rintro x ⟨c, hc, e⟩
    refine ⟨-c, D.C_stable.neg hc, ?_⟩
    rw [← D.neg_add_neg]
    exact D.NL_stable.neg e
  act := by
    rintro a x ⟨c, hc, e⟩
    refine ⟨D.act a c, D.C_stable.act a hc, ?_⟩
    rw [← D.act_neg, ← D.act_add]
    exact D.NL_stable.act a e

theorem gap_iff_sum (x : M) (hx : D.NM x) :
    D.Gap x ↔ ∃ c l, D.TK c ∧ D.NL l ∧ x = c + l := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, x + -c, hc.1, h, by rw [D.add_comm c, D.diff_add_back]⟩
  · rintro ⟨c, l, hc, hl, rfl⟩
    have e := D.NM_stable.add hx (D.NM_stable.neg (D.NL_sub_NM hl))
    rw [D.add_assoc, D.add_neg, D.add_zero] at e
    refine ⟨c, ⟨hc, e⟩, ?_⟩
    rwa [D.add_comm c, D.add_assoc, D.add_neg, D.add_zero]

def Middle : Type := Quotient (D.modSpace D.NM D.NL_stable)
def Remainder : Type := Quotient (D.modSpace D.NM D.Gap_stable)

def middleMk (x : M) (h : D.NM x) : D.Middle :=
  Quotient.mk (D.modSpace D.NM D.NL_stable) ⟨x, h⟩

def remainderMk (x : M) (h : D.NM x) : D.Remainder :=
  Quotient.mk (D.modSpace D.NM D.Gap_stable) ⟨x, h⟩

theorem middleEq (x y : M) (hx : D.NM x) (hy : D.NM y) :
    D.middleMk x hx = D.middleMk y hy ↔ D.NL (x + -y) :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

theorem remainderEq (x y : M) (hx : D.NM x) (hy : D.NM y) :
    D.remainderMk x hx = D.remainderMk y hy ↔ D.Gap (x + -y) :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

def embedTarget (t : D.Target) : D.Middle :=
  Quotient.liftOn t (fun x => D.middleMk x.val x.property.2)
    (by
      intro x y h
      exact (D.middleEq _ _ _ _).mpr (show D.E _ from h).2)

theorem embedTarget_injective : Function.Injective D.embedTarget := by
  intro t u
  obtain ⟨x, hx, rfl⟩ := D.mkTarget_surj t
  obtain ⟨y, hy, rfl⟩ := D.mkTarget_surj u
  intro e
  exact (D.mkTarget_eq _ _ _ _).mpr
    ⟨(D.C_stable.add hx (D.C_stable.neg hy)).1, (D.middleEq x y hx.2 hy.2).mp e⟩

def embedCoker (hp : D.Powers) (c : D.Coker hp) : D.Middle :=
  D.embedTarget (D.obstruction hp c)

def projectLoss (v : D.Middle) : D.Remainder :=
  Quotient.liftOn v (fun x => D.remainderMk x.val x.property)
    (by
      intro x y h
      exact (D.remainderEq _ _ _ _).mpr (D.NL_in_Gap h))

theorem projectLoss_zero (x : M) (h : D.NM x) :
    D.projectLoss (D.middleMk x h) = D.remainderMk 0 D.NM_stable.zero ↔ D.Gap x := by
  change D.remainderMk x h = _ ↔ _
  rw [D.remainderEq, D.neg_zero, D.add_zero]

theorem loss_exact (hp : D.Powers) :
    Function.Injective (D.embedCoker hp) ∧ Function.Surjective D.projectLoss ∧
    ∀ v, D.projectLoss v = D.remainderMk 0 D.NM_stable.zero ↔
      ∃ c : D.Coker hp, D.embedCoker hp c = v := by
  refine ⟨fun _ _ h => D.obstruction_injective hp (D.embedTarget_injective h), ?_, ?_⟩
  · intro y
    exact Quotient.inductionOn y (fun x => ⟨D.middleMk x.val x.property, rfl⟩)
  · intro v
    refine Quotient.inductionOn v ?_
    intro x
    change D.projectLoss (D.middleMk x.val x.property) = _ ↔
      ∃ c, D.embedCoker hp c = D.middleMk x.val x.property
    rw [D.projectLoss_zero]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨c, e⟩ := D.obstruction_surjective hp (D.mkTarget y hy)
      refine ⟨c, ?_⟩
      rw [embedCoker, e]
      exact ((D.middleEq x.val y x.property hy.2).mpr h).symm
    · rintro ⟨c, h⟩
      obtain ⟨y, hy, e⟩ := D.mkTarget_surj (D.obstruction hp c)
      rw [embedCoker, ← e] at h
      exact ⟨y, hy, (D.middleEq x.val y x.property hy.2).mp h.symm⟩

def middleAdd (v w : D.Middle) : D.Middle := D.qSum D.NM_stable D.NL_stable v w
def middleAct (a : k) (v : D.Middle) : D.Middle := D.qAct D.NM_stable D.NL_stable a v
def remainderAdd (v w : D.Remainder) : D.Remainder := D.qSum D.NM_stable D.Gap_stable v w
def remainderAct (a : k) (v : D.Remainder) : D.Remainder := D.qAct D.NM_stable D.Gap_stable a v

theorem loss_linear (hp : D.Powers) :
    (∀ c d, D.embedCoker hp (D.cokerAdd hp c d) =
      D.middleAdd (D.embedCoker hp c) (D.embedCoker hp d)) ∧
    (∀ a c, D.embedCoker hp (D.cokerAct hp a c) = D.middleAct a (D.embedCoker hp c)) ∧
    (∀ v w, D.projectLoss (D.middleAdd v w) = D.remainderAdd (D.projectLoss v) (D.projectLoss w)) ∧
    (∀ a v, D.projectLoss (D.middleAct a v) = D.remainderAct a (D.projectLoss v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c d
    unfold embedCoker
    rw [D.obstruction_add]
    obtain ⟨x, hx, e⟩ := D.mkTarget_surj (D.obstruction hp c)
    obtain ⟨y, hy, f⟩ := D.mkTarget_surj (D.obstruction hp d)
    rw [← e, ← f]
    rfl
  · intro a c
    unfold embedCoker
    rw [D.obstruction_act]
    obtain ⟨x, hx, e⟩ := D.mkTarget_surj (D.obstruction hp c)
    rw [← e]
    rfl
  · exact fun v w => Quotient.inductionOn₂ v w (fun _ _ => rfl)
  · exact fun a v => Quotient.inductionOn v (fun _ => rfl)

/-- The map x ↦ [N x] is onto and has kernel L + ker N. -/
def viaN (x : M) : D.Middle := D.middleMk (D.N x) ⟨x, rfl⟩

theorem viaN_onto : Function.Surjective D.viaN := by
  intro v
  refine Quotient.inductionOn v ?_
  intro x
  obtain ⟨u, e⟩ := x.property
  refine ⟨u, (D.middleEq (D.N u) x.val ⟨u, rfl⟩ x.property).mpr ?_⟩
  rw [e, D.add_neg]
  exact D.NL_stable.zero

theorem viaN_linear :
    (∀ x y, D.viaN (x + y) = D.middleAdd (D.viaN x) (D.viaN y)) ∧
    (∀ a x, D.viaN (D.act a x) = D.middleAct a (D.viaN x)) := by
  constructor
  · intro x y
    apply (D.middleEq (D.N (x + y)) (D.N x + D.N y) ⟨_, rfl⟩
      (D.NM_stable.add ⟨x, rfl⟩ ⟨y, rfl⟩)).mpr
    rw [D.N_add, D.add_neg]
    exact D.NL_stable.zero
  · intro a x
    apply (D.middleEq (D.N (D.act a x)) (D.act a (D.N x)) ⟨_, rfl⟩
      (D.NM_stable.act a ⟨x, rfl⟩)).mpr
    rw [D.N_act, D.add_neg]
    exact D.NL_stable.zero

theorem viaN_eq (x y : M) :
    D.viaN x = D.viaN y ↔ ∃ l w, D.L l ∧ D.N w = 0 ∧ x + -y = l + w := by
  refine (D.middleEq (D.N x) (D.N y) ⟨x, rfl⟩ ⟨y, rfl⟩).trans ?_
  rw [← D.N_neg, ← D.N_add]
  constructor
  · rintro ⟨l, hl, e⟩
    refine ⟨l, (x + -y) + -l, hl, ?_, ?_⟩
    · rw [D.N_add, e, D.N_neg, D.add_neg]
    · rw [D.add_comm l, D.diff_add_back]
  · rintro ⟨l, w, hl, hw, e⟩
    exact ⟨l, hl, by rw [e, D.N_add, hw, D.add_zero]⟩

def topPower (x : M) := iter D.T (D.s - 1) x
def topRange : Type := {t : M // ∃ x, D.topPower x = t}
def atTop (x : M) : D.topRange := ⟨D.topPower x, x, rfl⟩

theorem topSum (x y : M) : D.topPower (x + y) = D.topPower x + D.topPower y :=
  iterate_combine D.T D.T_add _ _ _

theorem topScale (a : k) (x : M) : D.topPower (D.act a x) = D.act a (D.topPower x) :=
  iterate_commute D.T _ (D.T_act a) _ _

theorem top_eq (x y : M) : D.topPower x = D.topPower y ↔ D.L (x + -y) := by
  change _ ↔ D.topPower (x + -y) = 0
  have n : D.topPower (-y) = -D.topPower y := iterate_commute D.T _ D.T_neg _ _
  rw [D.topSum, n]
  exact ⟨fun e => by rw [e, D.add_neg], fun h => D.add_right_cancel (h.trans (D.add_neg _).symm)⟩

theorem viaN_top (x y : M) : D.viaN x = D.viaN y ↔
    ∃ w, D.N w = 0 ∧ D.topPower (x + -y) = D.topPower w := by
  rw [D.viaN_eq]
  constructor
  · rintro ⟨l, w, hl, hw, e⟩
    refine ⟨w, hw, ?_⟩
    rw [e, D.topSum, show D.topPower l = 0 from hl, D.zero_add]
  · rintro ⟨w, hw, e⟩
    exact ⟨(x + -y) + -w, w, (D.top_eq _ _).mp e, hw, (D.diff_add_back _ _).symm⟩

/-- A choice of preimage implements the map; the formula below shows it
is independent of the choice and is onto NM/NL. -/
noncomputable def fromTop (t : D.topRange) : D.Middle := D.viaN (Classical.choose t.property)

theorem fromTop_formula (x : M) : D.fromTop (D.atTop x) = D.viaN x := by
  apply (D.viaN_eq _ _).mpr
  have e : D.topPower (Classical.choose (D.atTop x).property) = D.topPower x :=
    Classical.choose_spec (D.atTop x).property
  exact ⟨_, 0, (D.top_eq _ _).mp e, D.N_zero, (D.add_zero _).symm⟩

theorem atTop_onto : Function.Surjective D.atTop := by
  intro t
  obtain ⟨x, e⟩ := t.property
  exact ⟨x, Subtype.ext e⟩

theorem fromTop_onto : Function.Surjective D.fromTop := by
  intro v
  obtain ⟨x, rfl⟩ := D.viaN_onto v
  exact ⟨D.atTop x, D.fromTop_formula x⟩

theorem fromTop_kernel (t : D.topRange) : D.fromTop t = D.viaN 0 ↔
    ∃ w, D.N w = 0 ∧ t.val = D.topPower w := by
  obtain ⟨x, rfl⟩ := D.atTop_onto t
  rw [D.fromTop_formula, D.viaN_top, D.neg_zero, D.add_zero]
  rfl

def topAdd (t u : D.topRange) : D.topRange :=
  ⟨t.val + u.val, by
    obtain ⟨x, e⟩ := t.property
    obtain ⟨y, f⟩ := u.property
    exact ⟨x+y, by rw [D.topSum, e, f]⟩⟩

def topAct (a : k) (t : D.topRange) : D.topRange :=
  ⟨D.act a t.val, by
    obtain ⟨x, e⟩ := t.property
    exact ⟨D.act a x, by rw [D.topScale, e]⟩⟩

theorem fromTop_linear :
    (∀ t u, D.fromTop (D.topAdd t u) = D.middleAdd (D.fromTop t) (D.fromTop u)) ∧
    (∀ a t, D.fromTop (D.topAct a t) = D.middleAct a (D.fromTop t)) := by
  constructor
  · intro t u
    obtain ⟨x, rfl⟩ := D.atTop_onto t
    obtain ⟨y, rfl⟩ := D.atTop_onto u
    have e : D.topAdd (D.atTop x) (D.atTop y) = D.atTop (x+y) := Subtype.ext (D.topSum x y).symm
    rw [e, D.fromTop_formula, D.fromTop_formula, D.fromTop_formula, D.viaN_linear.1]
  · intro a t
    obtain ⟨x, rfl⟩ := D.atTop_onto t
    have e : D.topAct a (D.atTop x) = D.atTop (D.act a x) := Subtype.ext (D.topScale a x).symm
    rw [e, D.fromTop_formula, D.fromTop_formula, D.viaN_linear.2]

theorem no_first_loss : Function.Injective D.fromTop ↔ ∀ w, D.N w = 0 → D.L w := by
  constructor
  · intro h w hw
    have e : D.fromTop (D.atTop w) = D.fromTop (D.atTop 0) := by
      rw [D.fromTop_formula 0, D.fromTop_kernel]
      exact ⟨w, hw, rfl⟩
    exact (congrArg Subtype.val (h e)).trans D.L_zero
  · intro h t u e
    obtain ⟨x, rfl⟩ := D.atTop_onto t
    obtain ⟨y, rfl⟩ := D.atTop_onto u
    rw [D.fromTop_formula, D.fromTop_formula, D.viaN_top] at e
    obtain ⟨w, hw, eq⟩ := e
    exact Subtype.ext ((D.top_eq x y).mpr (eq.trans (h w hw)))

theorem no_second_loss (hp : D.Powers) : Function.Surjective (D.embedCoker hp) ↔
    ∀ x, D.NM x → ∃ c l, D.TK c ∧ D.NL l ∧ x = c + l := by
  constructor
  · intro h x hx
    exact (D.gap_iff_sum x hx).mp ((D.projectLoss_zero x hx).mp
      (((D.loss_exact hp).2.2 _).mpr (h _)))
  · intro h v
    apply ((D.loss_exact hp).2.2 v).mp
    refine Quotient.inductionOn v ?_
    intro x
    exact (D.projectLoss_zero x.val x.property).mpr
      ((D.gap_iff_sum x.val x.property).mpr (h _ x.property))

/-- The structural no-loss criterion. Since fromTop is onto and embedCoker
is injective, its left side says that both comparison maps are bijective. -/
theorem no_loss_criterion (hp : D.Powers) :
    (Function.Injective D.fromTop ∧ Function.Surjective (D.embedCoker hp)) ↔
      (∀ w, D.N w = 0 → D.L w) ∧
      (∀ x, D.NM x → ∃ c l, D.TK c ∧ D.NL l ∧ x = c + l) := by
  rw [D.no_first_loss, D.no_second_loss hp]

end Fixed.Data

#print axioms Fixed.Data.Gap
#print axioms Fixed.Data.NL_in_Gap
#print axioms Fixed.Data.Gap_stable
#print axioms Fixed.Data.gap_iff_sum
#print axioms Fixed.Data.Middle
#print axioms Fixed.Data.Remainder
#print axioms Fixed.Data.middleMk
#print axioms Fixed.Data.remainderMk
#print axioms Fixed.Data.middleEq
#print axioms Fixed.Data.remainderEq
#print axioms Fixed.Data.embedTarget
#print axioms Fixed.Data.embedTarget_injective
#print axioms Fixed.Data.embedCoker
#print axioms Fixed.Data.projectLoss
#print axioms Fixed.Data.projectLoss_zero
#print axioms Fixed.Data.loss_exact
#print axioms Fixed.Data.middleAdd
#print axioms Fixed.Data.middleAct
#print axioms Fixed.Data.remainderAdd
#print axioms Fixed.Data.remainderAct
#print axioms Fixed.Data.loss_linear
#print axioms Fixed.Data.viaN
#print axioms Fixed.Data.viaN_onto
#print axioms Fixed.Data.viaN_linear
#print axioms Fixed.Data.viaN_eq
#print axioms Fixed.Data.topPower
#print axioms Fixed.Data.topRange
#print axioms Fixed.Data.atTop
#print axioms Fixed.Data.topSum
#print axioms Fixed.Data.topScale
#print axioms Fixed.Data.top_eq
#print axioms Fixed.Data.viaN_top
#print axioms Fixed.Data.fromTop
#print axioms Fixed.Data.fromTop_formula
#print axioms Fixed.Data.atTop_onto
#print axioms Fixed.Data.fromTop_onto
#print axioms Fixed.Data.fromTop_kernel
#print axioms Fixed.Data.topAdd
#print axioms Fixed.Data.topAct
#print axioms Fixed.Data.fromTop_linear
#print axioms Fixed.Data.no_first_loss
#print axioms Fixed.Data.no_second_loss
#print axioms Fixed.Data.no_loss_criterion


/-! Finite coordinate elimination over a field, in fraction-free form.
The scalar hypotheses are written out (indeed, no division is needed).
Rows and columns are Nat-indexed, with only the specified finite ranges used.
-/
namespace Bound

structure Scalar (k : Type) [Zero k] [One k] [Add k] [Mul k] [Neg k] where
  add_assoc : ∀ a b c : k, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : k, a + b = b + a
  zero_add : ∀ a : k, 0 + a = a
  add_zero : ∀ a : k, a + 0 = a
  add_neg : ∀ a : k, a + -a = 0
  neg_add : ∀ a : k, -a + a = 0
  mul_assoc : ∀ a b c : k, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : k, a * b = b * a
  mul_add : ∀ a b c : k, a * (b + c) = a * b + a * c
  add_mul : ∀ a b c : k, (a + b) * c = a * c + b * c
  zero_mul : ∀ a : k, 0 * a = 0
  mul_zero : ∀ a : k, a * 0 = 0
  one_mul : ∀ a : k, 1 * a = a
  mul_one : ∀ a : k, a * 1 = a
  one_ne_zero : (1 : k) ≠ 0
  mul_ne_zero : ∀ a b : k, a ≠ 0 → b ≠ 0 → a * b ≠ 0

variable {k : Type} [Zero k] [One k] [Add k] [Mul k] [Neg k]
variable (S : Scalar k)

def sum (S : Scalar k) : Nat → (Nat → k) → k
  | 0, _ => 0
  | n + 1, g => sum S n g + g n

theorem sum_congr (n : Nat) (g h : Nat → k)
    (eq : ∀ i, i < n → g i = h i) : sum S n g = sum S n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i hi => eq i (by omega)), eq n (by omega)]

theorem sum_zero (n : Nat) (g : Nat → k)
    (eq : ∀ i, i < n → g i = 0) : sum S n g = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum]
    rw [ih (fun i hi => eq i (by omega)), eq n (by omega), S.add_zero]

include S in
theorem swap_add (a b c d : k) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [S.add_assoc a b, ← S.add_assoc b c, S.add_comm b c, S.add_assoc c, ← S.add_assoc a c]

theorem sum_add (n : Nat) (g h : Nat → k) :
    sum S n (fun i => g i + h i) = sum S n g + sum S n h := by
  induction n with
  | zero => simp only [sum, S.add_zero]
  | succ n ih =>
    simp only [sum, ih]
    exact swap_add S _ _ _ _

theorem sum_mul (n : Nat) (g : Nat → k) (a : k) :
    sum S n (fun i => g i * a) = sum S n g * a := by
  induction n with
  | zero => simp only [sum, S.zero_mul]
  | succ n ih => simp only [sum, ih, S.add_mul]

include S in
theorem add_left_cancel {a b c : k} (h : a + b = a + c) : b = c := by
  have e := congrArg (fun x => -a + x) h
  simpa only [← S.add_assoc, S.neg_add, S.zero_add] using e

include S in
theorem mul_neg (a b : k) : a * (-b) = -(a * b) := by
  apply add_left_cancel S (a := a * b)
  rw [← S.mul_add, S.add_neg, S.mul_zero, S.add_neg]

include S in
theorem neg_mul (a b : k) : (-a) * b = -(a * b) := by
  rw [S.mul_comm, mul_neg S, S.mul_comm b a]

include S in
theorem neg_zero : -(0 : k) = 0 := (S.zero_add _).symm.trans (S.add_neg 0)

include S in
theorem neg_sum (a b : k) : -(a + b) = -a + -b := by
  apply add_left_cancel S (a := a+b)
  rw [S.add_neg, swap_add S, S.add_neg, S.add_neg, S.zero_add]

theorem sum_neg (n : Nat) (g : Nat → k) :
    sum S n (fun i => -(g i)) = -(sum S n g) := by
  induction n with
  | zero => simp only [sum, neg_zero S]
  | succ n ih => simp only [sum, ih, neg_sum S]

def skip (p i : Nat) : Nat := if i < p then i else i + 1

theorem skip_ne (p i : Nat) : skip p i ≠ p := by
  unfold skip
  split <;> omega

theorem skip_lt {p i d : Nat} (h : i < d) : skip p i < d+1 := by
  unfold skip
  split <;> omega

def unskip (p i : Nat) : Nat := if i < p then i else i-1

theorem unskip_skip (p i : Nat) : unskip p (skip p i) = i := by
  unfold unskip skip
  split
  · rfl
  · split <;> omega

theorem sum_skip (d p : Nat) (g : Nat → k) (hp : p < d+1) :
    sum S (d+1) g = g p + sum S d (fun i => g (skip p i)) := by
  induction d with
  | zero =>
    have e : p = 0 := by omega
    subst p
    simp only [sum, S.zero_add, S.add_zero]
  | succ d ih =>
    by_cases h : p < d+1
    · have e : skip p d = d+1 := by unfold skip; split <;> omega
      simp only [sum]
      have step := ih h
      simp only [sum] at step
      rw [step, e, S.add_assoc]
    · have e : p = d+1 := by omega
      subst p
      simp only [sum]
      have q : sum S d (fun i => g (skip (d+1) i)) = sum S d g :=
        sum_congr S _ _ _ (by intro i hi; simp [skip, show i < d+1 by omega])
      rw [q, show skip (d+1) d = d by simp [skip], S.add_comm]

theorem independent_bound (d f : Nat) (a : Nat → Nat → k)
    (indep : ∀ c : Nat → k,
      (∀ j, j < f → sum S d (fun i => c i * a i j) = 0) →
      ∀ i, i < d → c i = 0) : d ≤ f := by
  induction f generalizing d a with
  | zero =>
    apply Classical.byContradiction
    intro h
    exact S.one_ne_zero (indep (fun _ => 1) (by omega) 0 (by omega))
  | succ f ih =>
    cases d with
    | zero => omega
    | succ d =>
      classical
      by_cases h : ∀ i, i < d+1 → a i f = 0
      · have hh : d+1 ≤ f := ih (d+1) a (by
          intro c hc
          apply indep
          intro j hj
          by_cases h' : j < f
          · exact hc j h'
          · have e : j = f := by omega
            subst j
            apply sum_zero S
            intro i hi
            rw [h i hi, S.mul_zero])
        omega
      · have hp : ∃ p, p < d+1 ∧ a p f ≠ 0 := by
          apply Classical.byContradiction
          intro h'
          apply h
          intro p p_lt
          apply Classical.byContradiction
          intro h''
          exact h' ⟨p, p_lt, h''⟩
        obtain ⟨p, p_lt, pivot_ne⟩ := hp
        let A := a p f
        let w := fun i j => A * a (skip p i) j + -(a (skip p i) f * a p j)
        suffices hc : d ≤ f by omega
        apply ih d w
        intro c hc i hi
        let C := sum S d (fun t => c t * a (skip p t) f)
        let b := fun t => if t = p then -C else c (unskip p t) * A
        have bp : b p = -C := by simp [b]
        have bs (t : Nat) : b (skip p t) = c t * A := by
          simp [b, skip_ne, unskip_skip]
        have hh (j : Nat) : sum S (d+1) (fun t => b t * a t j) =
            sum S d (fun t => c t * w t j) := by
          rw [sum_skip S d p _ p_lt, bp]
          have e : sum S d (fun t => b (skip p t) * a (skip p t) j) =
              sum S d (fun t => (c t * A) * a (skip p t) j) :=
            sum_congr S _ _ _ (by intro t ht; rw [bs])
          rw [e]
          symm
          calc
            sum S d (fun t => c t * w t j) =
                sum S d (fun t => (c t * A) * a (skip p t) j +
                  -( (c t * a (skip p t) f) * a p j)) := by
                    apply sum_congr S
                    intro t ht
                    simp only [w, S.mul_add, mul_neg S, S.mul_assoc]
            _ = sum S d (fun t => (c t * A) * a (skip p t) j) +
                  (-C) * a p j := by
                    rw [sum_add S, sum_neg S, sum_mul S, neg_mul S]
            _ = (-C) * a p j +
                sum S d (fun t => (c t * A) * a (skip p t) j) := S.add_comm _ _
        have origZero : ∀ j, j < f+1 → sum S (d+1) (fun t => b t * a t j) = 0 := by
          intro j hj
          rw [hh]
          by_cases h' : j < f
          · exact hc j h'
          · have e : j = f := by omega
            subst j
            apply sum_zero S
            intro t ht
            simp only [w, A, S.mul_comm (a p f) (a (skip p t) f), S.add_neg, S.mul_zero]
        have q := indep b origZero (skip p i) (skip_lt hi)
        rw [bs] at q
        apply Classical.byContradiction
        intro c_ne
        exact S.mul_ne_zero _ _ c_ne pivot_ne q

end Bound

#print axioms Bound.sum
#print axioms Bound.sum_congr
#print axioms Bound.sum_zero
#print axioms Bound.swap_add
#print axioms Bound.sum_add
#print axioms Bound.sum_mul
#print axioms Bound.add_left_cancel
#print axioms Bound.mul_neg
#print axioms Bound.neg_mul
#print axioms Bound.neg_zero
#print axioms Bound.neg_sum
#print axioms Bound.sum_neg
#print axioms Bound.skip
#print axioms Bound.skip_ne
#print axioms Bound.skip_lt
#print axioms Bound.unskip
#print axioms Bound.unskip_skip
#print axioms Bound.sum_skip
#print axioms Bound.independent_bound

/-! Numerical upper bounds given a coordinate chart for the top image.
The chart consists of linear coordinate functions on M, jointly
detecting zero on im(T^(s-1)). In a finite-dimensional vector space,
such a chart may be obtained by extending a basis of that image to M.
No dimension theorem or existence of the chart is used as an axiom. -/
namespace Rank326

variable {k M : Type} [Zero k] [One k] [Add k] [Mul k] [Neg k]
    [Zero M] [Add M] [Neg M] (D : Fixed.Data k M)

structure Coordinates (f : Nat) where
  coord : Fin f → M → k
  mapZero : ∀ j, coord j 0 = 0
  mapAdd : ∀ j x y, coord j (x + y) = coord j x + coord j y
  mapAct : ∀ j a x, coord j (D.act a x) = a * coord j x
  detectTop : ∀ x, (∀ j, coord j (Fixed.iter D.T (D.s - 1) x) = 0) →
    Fixed.iter D.T (D.s - 1) x = 0

variable (hz : ∀ x, D.act 0 x = 0)

omit [One k] [Add k] [Mul k] [Neg k] in
theorem combine_append {I : Type} (a : I → k) (v : I → M) (xs ys : List I) :
    Chains.combine (Connect326.space D 0 hz) a v (xs ++ ys) =
      Chains.combine (Connect326.space D 0 hz) a v xs +
      Chains.combine (Connect326.space D 0 hz) a v ys := by
  induction xs with
  | nil => rw [List.nil_append]; exact (D.zero_add _).symm
  | cons j js ih =>
    simp only [List.cons_append, Chains.combine, ih]
    exact (D.add_assoc _ _ _).symm

omit [One k] [Add k] [Mul k] [Neg k] in
theorem combine_map {I J : Type} (a : I → k) (v : I → M) (e : J → I) (js : List J) :
    Chains.combine (Connect326.space D 0 hz) a v (js.map e) =
      Chains.combine (Connect326.space D 0 hz) (fun j => a (e j)) (fun j => v (e j)) js := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [List.map_cons, Chains.combine, ih]

omit [Zero k] [One k] [Add k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D hz in
theorem finRange_add (m n : Nat) : List.finRange (m+n) =
    (List.finRange m).map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd m) := by
  change List.ofFn id = List.map _ (List.ofFn id) ++ List.map _ (List.ofFn id)
  rw [List.ofFn_add, List.map_ofFn, List.map_ofFn]
  rfl

theorem coord_combine (S : Bound.Scalar k) {f : Nat} (C : Coordinates D f)
    (j : Fin f) (a : Nat → k) (v : Nat → M) (d : Nat) :
    C.coord j (Chains.combine (Connect326.space D 0 hz)
      (fun i : Fin d => a i.val) (fun i : Fin d => v i.val) (List.finRange d)) =
      Bound.sum S d (fun i => a i * C.coord j (v i)) := by
  induction d with
  | zero => exact C.mapZero j
  | succ d ih =>
    rw [List.finRange_succ_last, combine_append D hz, combine_map D hz,
      C.mapAdd]
    change C.coord j (Chains.combine (Connect326.space D 0 hz)
      (fun i : Fin d => a i.val) (fun i : Fin d => v i.val) (List.finRange d)) +
      C.coord j (D.act (a d) (v d) + 0) = _
    rw [ih, D.add_zero, C.mapAct]
    rfl

omit [One k] [Add k] [Mul k] [Neg k] in
theorem iter_combine {d : Nat} (a : Fin d → k) (v : Fin d → M) :
    Fixed.iter D.T (D.s-1)
      (Chains.combine (Connect326.space D 0 hz) a v (List.finRange d)) =
      Chains.combine (Connect326.space D 0 hz) a
        (fun j => Fixed.iter D.T (D.s-1) (v j)) (List.finRange d) := by
  rw [← Connect326.t_power D 0 hz]
  change (Chains.powerMap (Connect326.space D 0 hz) (Connect326.tMap D 0 hz)
    (D.s-1)).toFun _ = _
  rw [Chains.combineMap]
  simp only [Chains.powerMap, Connect326.t_power]

/-- An independent family of top-image vectors contains at most f members. -/
theorem top_bound (S : Bound.Scalar k) {d f : Nat} (C : Coordinates D f)
    (v : Fin d → M)
    (indep : ∀ a : Fin d → k,
      Chains.combine (Connect326.space D 0 hz) a
        (fun j => Fixed.iter D.T (D.s-1) (v j)) (List.finRange d) = 0 →
      ∀ j, a j = 0) : d ≤ f := by
  let vNat : Nat → M := fun i => if h : i < d then v ⟨i,h⟩ else 0
  let mat : Nat → Nat → k := fun i j => if h : j < f then
    C.coord ⟨j,h⟩ (Fixed.iter D.T (D.s-1) (vNat i)) else 0
  apply Bound.independent_bound S d f mat
  intro c hc i hi
  let a : Fin d → k := fun j => c j.val
  have hrel := indep a
  apply hrel _ ⟨i,hi⟩
  rw [← iter_combine D hz]
  apply C.detectTop
  intro j
  rw [iter_combine D hz]
  have hv : (fun t : Fin d => Fixed.iter D.T (D.s-1) (vNat t.val)) =
      (fun t : Fin d => Fixed.iter D.T (D.s-1) (v t)) := by
    funext t
    simp only [vNat, t.isLt, dite_eq_left, Fin.eta]
  rw [← hv]
  change C.coord j (Chains.combine (Connect326.space D 0 hz)
    (fun t : Fin d => c t.val)
    (fun t : Fin d => Fixed.iter D.T (D.s-1) (vNat t.val)) (List.finRange d)) = 0
  rw [coord_combine D hz S C j c (fun n => Fixed.iter D.T (D.s-1) (vNat n))]
  simpa only [mat, j.isLt, dite_eq_left, Fin.eta] using hc j.val j.isLt

include hz in
/-- If f coordinates suffice to detect zero on the top image, d independent
    classes in the actual defect quotient entail d ≤ f. -/
theorem defect_bound (S : Bound.Scalar k) {d f : Nat} (C : Coordinates D f)
    (q : Fin d → D.Defect) (hq : Connect326.Independent D 0 d q) : d ≤ f := by
  obtain ⟨R⟩ := Connect326.existsLiftFamily D d q
  exact top_bound D hz S C R.v
    (fun a ha => Connect326.tops_independent D 0 hz d q hq R a ha)

include hz in
/-- The two image blocks give twice as many independent vectors in
    the same top image when r=s=2. -/
theorem square_defect_bound (S : Bound.Scalar k) {d f : Nat} (C : Coordinates D f)
    (q : Fin d → D.Defect) (hq : Connect326.Independent D 0 d q)
    (hr : D.r = 2) (hs : D.s = 2) : 2*d ≤ f := by
  obtain ⟨R⟩ := Connect326.existsLiftFamily D d q
  have h : d+d ≤ f := by
    apply top_bound D hz S C (Fin.addCases R.u R.v)
    intro a ha i
    rw [hs] at ha
    change Chains.combine (Connect326.space D 0 hz) a
      (fun j => D.T (Fin.addCases R.u R.v j)) (List.finRange (d+d)) = 0 at ha
    rw [finRange_add, combine_append D hz, combine_map D hz, combine_map D hz] at ha
    simp only [Fin.addCases_left, Fin.addCases_right] at ha
    obtain ⟨hu,hv⟩ := Connect326.squareImages D 0 hz d q hq R hr hs _ _ ha
    exact Fin.addCases hu hv i
  omega

end Rank326

#print axioms Rank326.combine_append
#print axioms Rank326.combine_map
#print axioms Rank326.finRange_add
#print axioms Rank326.coord_combine
#print axioms Rank326.iter_combine
#print axioms Rank326.top_bound
#print axioms Rank326.defect_bound
#print axioms Rank326.square_defect_bound

/- Structural realization of defects with a fixed T. The endomorphism
   on the top image can be chosen independently of the previous N. -/
namespace Fixed.Data
variable {k M : Type} [Zero M] [Add M] [Neg M] (D : Data k M)

def top (x : M) : Prop := ∃ v : M, x = iter D.T (D.s-1) v

structure TopMap where
  f : M → M
  f_zero : f 0 = 0
  f_add : ∀ x y, f (x+y) = f x + f y
  f_act : ∀ a x, f (D.act a x) = D.act a (f x)
  f_top : ∀ {x}, D.top x → D.top (f x)

omit [Zero M] [Add M] [Neg M] in
theorem realize_iter_sum (F : M → M) (a b : Nat) (x : M) :
    iter F (a+b) x = iter F a (iter F b x) := by
  induction a with
  | zero => rw [Nat.zero_add, iter]
  | succ a ih => rw [Nat.succ_add, iter, ih, iter]

omit [Add M] [Neg M] in
theorem realize_iter_zero (F : M → M) (h0 : F 0 = 0) (m n : Nat)
    (hm : m ≤ n) (x : M) (h : iter F m x = 0) : iter F n x = 0 := by
  have e : n = (n-m)+m := by omega
  rw [e, realize_iter_sum, h, iterate_origin F h0]

theorem top_T {x : M} (hx : D.top x) : D.T x = 0 := by
  obtain ⟨v, rfl⟩ := hx
  change iter D.T (D.s-1+1) v = 0
  rw [show D.s-1+1 = D.s by have := D.hs; omega]
  exact D.tNil v

theorem top_L {x : M} (hx : D.top x) : D.L x := by
  unfold L
  exact realize_iter_zero D.T D.T_zero 1 (D.s-1) (by have := D.hs; omega)
    x (D.top_T hx)

def realizeN (b : D.TopMap) (x : M) : M := b.f (iter D.T (D.s-1) x)

theorem realizeN_add (b : D.TopMap) (x y : M) :
    D.realizeN b (x+y) = D.realizeN b x + D.realizeN b y := by
  unfold realizeN
  rw [iterate_combine D.T D.T_add, b.f_add]

theorem realizeN_zero (b : D.TopMap) : D.realizeN b 0 = 0 := by
  unfold realizeN
  rw [iterate_origin D.T D.T_zero, b.f_zero]

theorem realizeN_act (b : D.TopMap) (a : k) (x : M) :
    D.realizeN b (D.act a x) = D.act a (D.realizeN b x) := by
  unfold realizeN
  rw [iterate_commute D.T (D.act a) (D.T_act a), b.f_act]

theorem realizeN_top (b : D.TopMap) (x : M) : D.top (D.realizeN b x) :=
  b.f_top ⟨x, rfl⟩

theorem realizeN_L (b : D.TopMap) {x : M} (hx : D.L x) : D.realizeN b x = 0 := by
  unfold realizeN
  rw [show iter D.T (D.s-1) x = 0 from hx, b.f_zero]

theorem realizeN_T (b : D.TopMap) (x : M) : D.realizeN b (D.T x) = 0 :=
  D.realizeN_L b (D.T_L x)

theorem T_realizeN (b : D.TopMap) (x : M) : D.T (D.realizeN b x) = 0 :=
  D.top_T (D.realizeN_top b x)

theorem realizeN_squared (b : D.TopMap) (x : M) :
    D.realizeN b (D.realizeN b x) = 0 :=
  D.realizeN_L b (D.top_L (D.realizeN_top b x))

def realize (b : D.TopMap) : Data k M := {
  D with
  N := D.realizeN b
  nNil := fun x => realize_iter_zero _ (D.realizeN_zero b) 2 D.r D.hr x
    (D.realizeN_squared b x)
  NT := fun x => (D.realizeN_T b x).trans (D.T_realizeN b x).symm
  N_add := D.realizeN_add b
  N_zero := D.realizeN_zero b
  N_act := D.realizeN_act b
}

theorem realize_NM_iff (b : D.TopMap) (x : M) :
    (D.realize b).NM x ↔ ∃ u, D.top u ∧ x = b.f u := by
  constructor
  · rintro ⟨v, e⟩
    exact ⟨iter D.T (D.s-1) v, ⟨v, rfl⟩, e⟩
  · rintro ⟨u, ⟨v, rfl⟩, h⟩
    exact ⟨v, h⟩

theorem realize_NL_zero (b : D.TopMap) (x : M) : (D.realize b).NL x ↔ x = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact h.trans (D.realizeN_L b hv)
  · rintro rfl
    exact ⟨0, D.L_zero, (D.realizeN_zero b).symm⟩

theorem realize_E_zero (b : D.TopMap) (x : M) : (D.realize b).E x ↔ x = 0 := by
  constructor
  · exact fun h => (D.realize_NL_zero b x).mp h.2
  · rintro rfl
    exact (D.realize b).E_stable.zero

theorem realize_K_big (b : D.TopMap) (hr : 3 ≤ D.r) (x : M) :
    (D.realize b).K x :=
  realize_iter_zero _ (D.realizeN_zero b) 2 (D.r-1) (by omega) x (D.realizeN_squared b x)

theorem realize_TK_image (b : D.TopMap) (h : 3 ≤ D.r ∨ 3 ≤ D.s ∨
    ∀ x, D.top x → b.f (b.f x) = 0) {x : M}
    (hx : (D.realize b).NM x) : (D.realize b).TK x := by
  obtain ⟨v, ev⟩ := hx
  have hx' : D.top x := ev.symm ▸ D.realizeN_top b v
  obtain ⟨w, ew⟩ := hx'
  refine ⟨iter D.T (D.s-2) w, ?_, ?_⟩
  · have hz : D.realizeN b (iter D.T (D.s-2) w) = 0 ∨ 3 ≤ D.r := by
      rcases h with hr | hs | hsq
      · exact Or.inr hr
      · apply Or.inl
        apply D.realizeN_L b
        unfold L
        rw [← realize_iter_sum]
        exact realize_iter_zero D.T D.T_zero D.s _ (by omega) w (D.tNil w)
      · by_cases hs : 3 ≤ D.s
        · apply Or.inl
          apply D.realizeN_L b
          unfold L
          rw [← realize_iter_sum]
          exact realize_iter_zero D.T D.T_zero D.s _ (by omega) w (D.tNil w)
        · have h2 : D.s = 2 := by have := D.hs; omega
          apply Or.inl
          unfold realizeN
          have e : iter D.T 1 w = x := by
            rw [h2, show 2-1 = 1 by decide] at ew
            exact ew.symm
          rw [h2, show 2-2 = 0 by decide, iter, show 2-1 = 1 by decide, e, ev]
          exact hsq _ ⟨v, rfl⟩
    rcases hz with hn | hr
    · exact realize_iter_zero _ (D.realizeN_zero b) 1 (D.r-1)
        (by have := D.hr; omega) _ hn
    · exact D.realize_K_big b hr _
  · change x = D.T (iter D.T (D.s-2) w)
    change x = iter D.T (D.s-2+1) w
    rwa [show D.s-2+1 = D.s-1 by have := D.hs; omega]

theorem realize_C_iff (b : D.TopMap) (h : 3 ≤ D.r ∨ 3 ≤ D.s ∨
    ∀ x, D.top x → b.f (b.f x) = 0) (x : M) :
    (D.realize b).C x ↔ (D.realize b).NM x :=
  ⟨fun h => h.2, fun hx => ⟨D.realize_TK_image b h hx, hx⟩⟩

theorem realize_C_exceptional (b : D.TopMap) (hr : D.r = 2) (hs : D.s = 2)
    (x : M) : (D.realize b).C x ↔ (∃ u, D.top u ∧ x = b.f u) ∧ b.f x = 0 := by
  constructor
  · rintro ⟨⟨w, hw, e⟩, hx⟩
    refine ⟨(D.realize_NM_iff b x).mp hx, ?_⟩
    change iter (D.realizeN b) (D.r-1) w = 0 at hw
    rw [hr, show 2-1 = 1 by decide] at hw
    change D.realizeN b w = 0 at hw
    unfold realizeN at hw
    rw [hs, show 2-1 = 1 by decide] at hw
    exact e.symm ▸ hw
  · rintro ⟨hx, hb⟩
    have hy := (D.realize_NM_iff b x).mpr hx
    obtain ⟨v, hv, h⟩ := hx
    obtain ⟨w, hw⟩ := b.f_top hv
    have e : x = D.T w := by
      rw [h, hw, hs]
      rfl
    refine ⟨⟨w, ?_, e⟩, hy⟩
    change iter (D.realizeN b) (D.r-1) w = 0
    rw [hr, show 2-1 = 1 by decide]
    change D.realizeN b w = 0
    unfold realizeN
    rw [hs, show 2-1 = 1 by decide]
    change b.f (D.T w) = 0
    rwa [← e]

end Fixed.Data

namespace Fixed.Data
variable {k M : Type} [Zero M] [Add M] [Neg M] (D : Data k M)

def realizeTargetVal (b : D.TopMap) (v : (D.realize b).Target) : M :=
  Quotient.liftOn v (fun x => x.val) (by
    intro x y h
    have e := (D.realize_E_zero b _).mp h
    have e' := congrArg (fun w => w + y.val) e
    rw [D.diff_add_back, D.zero_add] at e'
    exact e')

theorem realizeTargetVal_mk (b : D.TopMap) (x : M) (hx : (D.realize b).C x) :
    D.realizeTargetVal b ((D.realize b).mkTarget x hx) = x := rfl

theorem realizeTargetVal_injective (b : D.TopMap) :
    Function.Injective (D.realizeTargetVal b) := by
  intro u v
  obtain ⟨x, hx, rfl⟩ := (D.realize b).mkTarget_surj u
  obtain ⟨y, hy, rfl⟩ := (D.realize b).mkTarget_surj v
  intro h
  change x = y at h
  subst y
  rfl

theorem realizeTargetVal_image (b : D.TopMap) (x : M) :
    (∃ v, D.realizeTargetVal b v = x) ↔ (D.realize b).C x := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (D.realize b).mkTarget_surj v
    exact hy
  · exact fun hx => ⟨(D.realize b).mkTarget x hx, rfl⟩

theorem realizeTargetVal_add (b : D.TopMap) (u v : (D.realize b).Target) :
    D.realizeTargetVal b ((D.realize b).targetAdd u v) =
      D.realizeTargetVal b u + D.realizeTargetVal b v := by
  obtain ⟨x, hx, rfl⟩ := (D.realize b).mkTarget_surj u
  obtain ⟨y, hy, rfl⟩ := (D.realize b).mkTarget_surj v
  rfl

theorem realizeTargetVal_act (b : D.TopMap) (a : k) (u : (D.realize b).Target) :
    D.realizeTargetVal b ((D.realize b).targetAct a u) =
      D.act a (D.realizeTargetVal b u) := by
  obtain ⟨x, hx, rfl⟩ := (D.realize b).mkTarget_surj u
  rfl

def realizeDefectVal (b : D.TopMap) (d : (D.realize b).Defect) : M :=
  D.realizeTargetVal b ((D.realize b).quotMap d)

theorem realizeDefectVal_injective (b : D.TopMap) :
    Function.Injective (D.realizeDefectVal b) :=
  fun _ _ h => (D.realize b).quotMap_inj (D.realizeTargetVal_injective b h)

theorem realizeDefectVal_image (b : D.TopMap) (x : M) :
    (∃ d, D.realizeDefectVal b d = x) ↔ (D.realize b).C x := by
  constructor
  · rintro ⟨d, h⟩
    exact (D.realizeTargetVal_image b x).mp ⟨(D.realize b).quotMap d, h⟩
  · intro h
    obtain ⟨v, hv⟩ := (D.realizeTargetVal_image b x).mpr h
    obtain ⟨d, rfl⟩ := (D.realize b).quotMap_surj v
    exact ⟨d, hv⟩

theorem realizeDefectVal_add (b : D.TopMap) (d e : (D.realize b).Defect) :
    D.realizeDefectVal b ((D.realize b).defectAdd d e) =
      D.realizeDefectVal b d + D.realizeDefectVal b e := by
  unfold realizeDefectVal
  rw [(D.realize b).quotMap_add, D.realizeTargetVal_add]

theorem realizeDefectVal_act (b : D.TopMap) (a : k) (d : (D.realize b).Defect) :
    D.realizeDefectVal b ((D.realize b).defectAct a d) =
      D.act a (D.realizeDefectVal b d) := by
  unfold realizeDefectVal
  rw [(D.realize b).quotMap_act, D.realizeTargetVal_act]

theorem realizeDefectVal_normal (b : D.TopMap) (h : 3 ≤ D.r ∨ 3 ≤ D.s ∨
    ∀ x, D.top x → b.f (b.f x) = 0) (x : M) :
    (∃ d, D.realizeDefectVal b d = x) ↔ ∃ u, D.top u ∧ x = b.f u := by
  rw [D.realizeDefectVal_image, D.realize_C_iff b h, D.realize_NM_iff]

theorem realizeDefectVal_exceptional (b : D.TopMap) (hr : D.r = 2) (hs : D.s = 2)
    (x : M) : (∃ d, D.realizeDefectVal b d = x) ↔
      (∃ u, D.top u ∧ x = b.f u) ∧ b.f x = 0 := by
  rw [D.realizeDefectVal_image, D.realize_C_exceptional b hr hs]

end Fixed.Data
#print axioms Fixed.Data.top
#print axioms Fixed.Data.realize_iter_sum
#print axioms Fixed.Data.realize_iter_zero
#print axioms Fixed.Data.top_T
#print axioms Fixed.Data.top_L
#print axioms Fixed.Data.realizeN
#print axioms Fixed.Data.realizeN_add
#print axioms Fixed.Data.realizeN_zero
#print axioms Fixed.Data.realizeN_act
#print axioms Fixed.Data.realizeN_top
#print axioms Fixed.Data.realizeN_L
#print axioms Fixed.Data.realizeN_T
#print axioms Fixed.Data.T_realizeN
#print axioms Fixed.Data.realizeN_squared
#print axioms Fixed.Data.realize
#print axioms Fixed.Data.realize_NM_iff
#print axioms Fixed.Data.realize_NL_zero
#print axioms Fixed.Data.realize_E_zero
#print axioms Fixed.Data.realize_K_big
#print axioms Fixed.Data.realize_TK_image
#print axioms Fixed.Data.realize_C_iff
#print axioms Fixed.Data.realize_C_exceptional
#print axioms Fixed.Data.realizeTargetVal
#print axioms Fixed.Data.realizeTargetVal_mk
#print axioms Fixed.Data.realizeTargetVal_injective
#print axioms Fixed.Data.realizeTargetVal_image
#print axioms Fixed.Data.realizeTargetVal_add
#print axioms Fixed.Data.realizeTargetVal_act
#print axioms Fixed.Data.realizeDefectVal
#print axioms Fixed.Data.realizeDefectVal_injective
#print axioms Fixed.Data.realizeDefectVal_image
#print axioms Fixed.Data.realizeDefectVal_add
#print axioms Fixed.Data.realizeDefectVal_act
#print axioms Fixed.Data.realizeDefectVal_normal
#print axioms Fixed.Data.realizeDefectVal_exceptional

/-!
Coordinate selection on the top space of the fixed nilpotent action.
An offset of zero gives a coordinate projection; an offset of d
shifts the next d coordinates onto the first d and squares to zero.
The existence of a basis or coordinate chart is not formalized by the code.
The chart supplied to the theorem is the usual linear coordinate
chart of the top subspace, extended linearly to the ambient module.
-/
namespace Fixed
variable {k : Type} [Zero k] [Add k] [Mul k]

/-- Embed d coordinates in an interval starting at t, zero elsewhere. -/
def padAt {d f : Nat} (t : Nat) (v : Fin d → k) : Fin f → k :=
  fun i => if h : t ≤ i.val ∧ i.val - t < d then v ⟨i.val - t, h.2⟩ else 0

/-- Read that interval of coordinates, assuming it fits. -/
def readAt {d f t : Nat} (ht : t+d ≤ f) (v : Fin f → k) : Fin d → k :=
  fun i => v ⟨t+i.val, by omega⟩

omit [Zero k] [Mul k] in
theorem readAt_add {d f t : Nat} (ht : t+d ≤ f) (u v : Fin f → k) :
    readAt ht (fun i => u i + v i) = fun i => readAt ht u i + readAt ht v i := rfl

omit [Add k] [Mul k] in
theorem readAt_padAt {d f t : Nat} (ht : t+d ≤ f) (v : Fin d → k) :
    readAt ht (padAt (f := f) t v) = v := by
  funext i
  simp only [readAt, padAt]
  rw [dite_eq_left (show t ≤ t+i.val ∧ t+i.val-t < d by omega)]
  congr
  omega

omit [Add k] [Mul k] in
theorem padAt_zero {d f : Nat} (t : Nat) :
    padAt (f := f) t (fun _ : Fin d => 0 : Fin d → k) = fun _ => 0 := by
  funext i
  unfold padAt
  split <;> rfl

omit [Mul k] in
theorem padAt_add {d f : Nat} (t : Nat) (h0 : (0:k)+0 = 0) (u v : Fin d → k) :
    padAt (f := f) t (fun i => u i + v i) = fun i => padAt t u i + padAt t v i := by
  funext i
  unfold padAt
  split
  · rfl
  · exact h0.symm

omit [Add k] in
theorem padAt_mul {d f : Nat} (t : Nat) (h0 : ∀ a : k, a*0 = 0) (a : k) (v : Fin d → k) :
    padAt (f := f) t (fun i => a*v i) = fun i => a*padAt t v i := by
  funext i
  unfold padAt
  split
  · rfl
  · exact (h0 a).symm

omit [Add k] [Mul k] in
theorem readAt_padFront_disjoint {d f t : Nat} (ht : t+d ≤ f) (h : d ≤ t)
    (v : Fin d → k) :
    readAt ht (padAt (f := f) 0 v) = fun _ => 0 := by
  funext i
  simp only [readAt, padAt, dite_eq_right (show ¬ (0 ≤ t+i.val ∧ t+i.val - 0 < d) by omega)]

namespace Data
variable {M : Type} [Zero M] [Add M] [Neg M] (D : Data k M)

structure Chart (f : Nat) where
  chart : M → Fin f → k
  encode : (Fin f → k) → M
  chart_zero : chart 0 = fun _ => 0
  chart_add : ∀ x y, chart (x+y) = fun i => chart x i + chart y i
  chart_act : ∀ (a:k) x, chart (D.act a x) = fun i => a*chart x i
  encode_zero : encode (fun _ => 0) = 0
  encode_add : ∀ v w, encode (fun i => v i + w i) = encode v + encode w
  encode_act : ∀ (a:k) v, encode (fun i => a*v i) = D.act a (encode v)
  chart_encode : ∀ v, chart (encode v) = v
  encode_top : ∀ v, D.top (encode v)
  encode_chart : ∀ {x}, D.top x → encode (chart x) = x
  zero_add_zero : (0:k)+0 = 0
  mul_zero : ∀ a:k, a*0 = 0

variable {d f t : Nat} (b : D.Chart f) (ht : t+d ≤ f)

/-- Auxiliary endomorphism B realizing the selected image. -/
def selector : D.TopMap where
  f x := b.encode (padAt 0 (readAt ht (b.chart x)))
  f_zero := by
    rw [b.chart_zero]
    change b.encode (padAt 0 (fun _ : Fin d => 0)) = 0
    rw [padAt_zero, b.encode_zero]
  f_add x y := by
    rw [b.chart_add]
    change b.encode (padAt 0 (fun i => readAt ht (b.chart x) i + readAt ht (b.chart y) i)) =
      b.encode (padAt 0 (readAt ht (b.chart x))) + b.encode (padAt 0 (readAt ht (b.chart y)))
    rw [padAt_add _ b.zero_add_zero, b.encode_add]
  f_act a x := by
    rw [b.chart_act]
    change b.encode (padAt 0 (fun i => a * readAt ht (b.chart x) i)) =
      D.act a (b.encode (padAt 0 (readAt ht (b.chart x))))
    rw [padAt_mul _ b.mul_zero, b.encode_act]
  f_top {_} _ := b.encode_top _

theorem selector_formula (x : M) : (D.selector b ht).f x =
    b.encode (padAt 0 (readAt ht (b.chart x))) := rfl

theorem selector_squared (h : d ≤ t) (x : M) :
    (D.selector b ht).f ((D.selector b ht).f x) = 0 := by
  simp only [D.selector_formula, b.chart_encode, readAt_padFront_disjoint ht h, padAt_zero, b.encode_zero]

/-- Every selected coordinate vector has a preimage in the top space. -/
theorem selector_on_top (v : Fin d → k) :
    (D.selector b ht).f (b.encode (padAt t v)) = b.encode (padAt 0 v) := by
  rw [D.selector_formula, b.chart_encode, readAt_padAt ht]

theorem selected_image_iff (x : M) :
    (∃ u, D.top u ∧ x = (D.selector b ht).f u) ↔
      ∃ v : Fin d → k, x = b.encode (padAt 0 v) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨_, b.encode_top (padAt t v), (D.selector_on_top b ht v).symm⟩


/-- The defect vectors in M for the selected realization are precisely
the vectors encoded from the first d coordinates. -/
theorem selected_defect_image
    (h : 3 ≤ D.r ∨ 3 ≤ D.s ∨ d ≤ t) (x : M) :
    (∃ q, D.realizeDefectVal (D.selector b ht) q = x) ↔
      ∃ v : Fin d → k, x = b.encode (padAt 0 v) := by
  have h' : 3 ≤ D.r ∨ 3 ≤ D.s ∨
      ∀ z, D.top z → (D.selector b ht).f ((D.selector b ht).f z) = 0 := by
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (fun z _ => D.selector_squared b ht h z))
  rw [D.realizeDefectVal_normal _ h', D.selected_image_iff b ht]

/-- Read first d coordinates of the vector representing a defect class. -/
def selectRead (q : (D.realize (D.selector b ht)).Defect) : Fin d → k :=
  readAt (t := 0) (show 0+d ≤ f by omega)
    (b.chart (D.realizeDefectVal (D.selector b ht) q))

theorem selectRead_inj (h : 3 ≤ D.r ∨ 3 ≤ D.s ∨ d ≤ t) :
    Function.Injective (D.selectRead b ht) := by
  intro q q' eq
  obtain ⟨v, hv⟩ := (D.selected_defect_image b ht h _).mp ⟨q, rfl⟩
  obtain ⟨v', hv'⟩ := (D.selected_defect_image b ht h _).mp ⟨q', rfl⟩
  unfold selectRead at eq
  rw [hv, hv', b.chart_encode, b.chart_encode, readAt_padAt, readAt_padAt] at eq
  exact D.realizeDefectVal_injective _ (hv.trans (eq ▸ hv'.symm))

theorem selectRead_surj (h : 3 ≤ D.r ∨ 3 ≤ D.s ∨ d ≤ t) :
    Function.Surjective (D.selectRead b ht) := by
  intro v
  obtain ⟨q, hq⟩ := (D.selected_defect_image b ht h _).mpr ⟨v, rfl⟩
  refine ⟨q, ?_⟩
  rw [selectRead, hq, b.chart_encode, readAt_padAt]

theorem selectRead_add (q q' : (D.realize (D.selector b ht)).Defect) :
    D.selectRead b ht ((D.realize (D.selector b ht)).defectAdd q q') =
      fun i => D.selectRead b ht q i + D.selectRead b ht q' i := by
  unfold selectRead
  rw [D.realizeDefectVal_add, b.chart_add]
  rfl

theorem selectRead_act (a : k) (q : (D.realize (D.selector b ht)).Defect) :
    D.selectRead b ht ((D.realize (D.selector b ht)).defectAct a q) =
      fun i => a * D.selectRead b ht q i := by
  unfold selectRead
  rw [D.realizeDefectVal_act, b.chart_act]
  rfl

omit [Zero k] [Add k] [Mul k] in
/-- Use the shift offset only for two involutions. -/
def selectOffset (d : Nat) : Nat :=
  if D.r = 2 ∧ D.s = 2 then d else 0

omit [Zero k] [Add k] [Mul k] in
theorem offsetCapacity (hcap : d ≤ f) (hex : D.r = 2 → D.s = 2 → 2*d ≤ f) :
    D.selectOffset d+d ≤ f := by
  unfold selectOffset
  split
  · rename_i h
    have g := hex h.1 h.2
    omega
  · omega

omit [Zero k] [Add k] [Mul k] in
theorem offsetValid (d : Nat) : 3 ≤ D.r ∨ 3 ≤ D.s ∨ d ≤ D.selectOffset d := by
  by_cases h : D.r = 2 ∧ D.s = 2
  · exact Or.inr (Or.inr (by rw [selectOffset, ite_eq_left h]; exact Nat.le_refl _))
  · have hr := D.hr
    have hs := D.hs
    omega

/-- This realization keeps the original module, its scalar action, the
second operator, and both orders. Only N is changed. -/
def realizeSelect (hcap : d ≤ f) (hex : D.r = 2 → D.s = 2 → 2*d ≤ f) : Data k M :=
  D.realize (D.selector b (D.offsetCapacity hcap hex))

/-- Every allowed d occurs with an actual additive, scalar-compatible
bijection of the defect quotient onto the d-coordinate space. -/
theorem select_range_model (hcap : d ≤ f) (hex : D.r = 2 → D.s = 2 → 2*d ≤ f) :
    ∃ φ : (D.realizeSelect b hcap hex).Defect → Fin d → k,
      Function.Injective φ ∧ Function.Surjective φ ∧
      (∀ q q', φ ((D.realizeSelect b hcap hex).defectAdd q q') =
        fun i => φ q i + φ q' i) ∧
      (∀ (a : k) q, φ ((D.realizeSelect b hcap hex).defectAct a q) =
        fun i => a * φ q i) := by
  let h := D.offsetCapacity hcap hex
  let v := D.offsetValid d
  exact ⟨D.selectRead b h, D.selectRead_inj b h v, D.selectRead_surj b h v,
    D.selectRead_add b h, D.selectRead_act b h⟩


/-- Existential form of the range theorem; the fixed operator and the
scalar action of the original space are unchanged. -/
theorem select_range (b : D.Chart f) (d : Nat) (hcap : d ≤ f)
    (hex : D.r = 2 → D.s = 2 → 2*d ≤ f) :
    ∃ R : Data k M, R.r = D.r ∧ R.s = D.s ∧ R.T = D.T ∧ R.act = D.act ∧
      ∃ φ : R.Defect → Fin d → k, Function.Injective φ ∧ Function.Surjective φ ∧
        (∀ u v, φ (R.defectAdd u v) = fun i => φ u i + φ v i) ∧
        (∀ (a : k) u, φ (R.defectAct a u) = fun i => a * φ u i) :=
  ⟨D.realizeSelect b hcap hex, rfl, rfl, rfl, rfl, D.select_range_model b hcap hex⟩

end Data
end Fixed

#print axioms Fixed.padAt
#print axioms Fixed.readAt
#print axioms Fixed.readAt_add
#print axioms Fixed.readAt_padAt
#print axioms Fixed.padAt_zero
#print axioms Fixed.padAt_add
#print axioms Fixed.padAt_mul
#print axioms Fixed.readAt_padFront_disjoint
#print axioms Fixed.Data.selector
#print axioms Fixed.Data.selector_formula
#print axioms Fixed.Data.selector_squared
#print axioms Fixed.Data.selector_on_top
#print axioms Fixed.Data.selected_image_iff
#print axioms Fixed.Data.selected_defect_image
#print axioms Fixed.Data.selectRead
#print axioms Fixed.Data.selectRead_inj
#print axioms Fixed.Data.selectRead_surj
#print axioms Fixed.Data.selectRead_add
#print axioms Fixed.Data.selectRead_act
#print axioms Fixed.Data.selectOffset
#print axioms Fixed.Data.offsetCapacity
#print axioms Fixed.Data.offsetValid
#print axioms Fixed.Data.realizeSelect
#print axioms Fixed.Data.select_range_model
#print axioms Fixed.Data.select_range

/-!
Exact range with the second action fixed.  A size d means an actual
additive, scalar-compatible bijection of the crossed-map cokernel
with the functions Fin d → k.  A coordinate chart of the top image
of the prescribed T is supplied; no dimension or independent-family
hypothesis is imposed on any of the cokernels.
-/
namespace Fixed.Data
variable {k M : Type} [Zero k] [One k] [Add k] [Mul k] [Neg k]
    [Zero M] [Add M] [Neg M] (D : Data k M)

/-- A linear coordinate model of the actual restriction cokernel. -/
def CokerSize (hp : D.Powers) (d : Nat) : Prop :=
  ∃ φ : D.Coker hp → Fin d → k,
    Function.Injective φ ∧ Function.Surjective φ ∧
    (∀ x y, φ (D.cokerAdd hp x y) = fun j => φ x j + φ y j) ∧
    (∀ a x, φ (D.cokerAct hp a x) = fun j => a * φ x j)

/-- Only the first operator varies; types, addition and zero are fixed. -/
def Occurs (d : Nat) : Prop :=
  ∃ R : Data k M, R.r = D.r ∧ R.s = D.s ∧ R.T = D.T ∧ R.act = D.act ∧
    ∃ hp : R.Powers, R.CokerSize hp d

omit [Zero k] [One k] [Neg k] in
/-- Transfer a parametrization across the proved map Coker → Defect.
Only surjectivity of the resulting map is needed for the upper bound. -/
theorem defect_coordinates (hp : D.Powers) {d : Nat} (h : D.CokerSize hp d) :
    ∃ φ : D.Defect → Fin d → k, Function.Surjective φ ∧
      (∀ x y, φ (D.defectAdd x y) = fun j => φ x j + φ y j) ∧
      (∀ a x, φ (D.defectAct a x) = fun j => a * φ x j) := by
  obtain ⟨f, _, hf, ha, hm⟩ := h
  let g := fun x => Classical.choose (D.toDefect_surjective hp x)
  have hg : ∀ x, D.toDefect hp (g x) = x :=
    fun x => Classical.choose_spec (D.toDefect_surjective hp x)
  refine ⟨fun x => f (g x), ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨D.toDefect hp x, congrArg f (D.toDefect_injective hp (hg _))⟩
  · intro x y
    have e : g (D.defectAdd x y) = D.cokerAdd hp (g x) (g y) := by
      apply D.toDefect_injective hp
      rw [hg, D.toDefect_add, hg, hg]
    exact (congrArg f e).trans (ha _ _)
  · intro a x
    have e : g (D.defectAct a x) = D.cokerAct hp a (g x) := by
      apply D.toDefect_injective hp
      rw [hg, D.toDefect_act, hg]
    exact (congrArg f e).trans (hm _ _)

omit [Zero k] [One k] [Neg k] in
theorem coker_coordinates (hp : D.Powers) {d : Nat} (φ : D.Defect → Fin d → k)
    (hi : Function.Injective φ) (hs : Function.Surjective φ)
    (ha : ∀ x y, φ (D.defectAdd x y) = fun j => φ x j + φ y j)
    (hm : ∀ a x, φ (D.defectAct a x) = fun j => a * φ x j) : D.CokerSize hp d := by
  refine ⟨fun x => φ (D.toDefect hp x), fun _ _ h => D.toDefect_injective hp (hi h),
    ?_, ?_, ?_⟩
  · intro v
    obtain ⟨x, rfl⟩ := hs v
    obtain ⟨y, rfl⟩ := D.toDefect_surjective hp x
    exact ⟨y, rfl⟩
  · intro x y
    exact (congrArg φ (D.toDefect_add hp x y)).trans (ha _ _)
  · intro a x
    exact (congrArg φ (D.toDefect_act hp a x)).trans (hm _ _)

variable (S : Bound.Scalar k)

include S in
theorem coordinates_origin {d : Nat} (φ : D.Defect → Fin d → k)
    (hm : ∀ a x, φ (D.defectAct a x) = fun j => a * φ x j) (j : Fin d) :
    φ (D.mkDefect 0 D.A_stable.zero) j = 0 := by
  have h0 : D.defectAct 0 (D.mkDefect 0 D.A_stable.zero) = D.mkDefect 0 D.A_stable.zero := by
    rw [D.mkDefect_act, D.mkDefect_eq, D.act_zero, D.add_neg]
    exact D.B_stable.zero
  have h := congrFun (hm 0 (D.mkDefect 0 D.A_stable.zero)) j
  rw [h0] at h
  exact h.trans (S.zero_mul _)

include S in
/-- Test a finite linear combination against coordinate j. -/
theorem coordinate_test {d : Nat} (φ : D.Defect → Fin d → k)
    (ha : ∀ x y, φ (D.defectAdd x y) = fun j => φ x j + φ y j)
    (hm : ∀ a x, φ (D.defectAct a x) = fun j => a * φ x j)
    (q : Fin d → D.Defect) (hq : ∀ i j, φ (q i) j = if j = i then 1 else 0)
    (a : Fin d → k) (j : Fin d) (js : List (Fin d)) (hn : js.Nodup) :
    φ (Connect326.quotientCombine D a q js) j = if j ∈ js then a j else 0 := by
  induction js with
  | nil =>
    rw [Connect326.quotientCombine, D.coordinates_origin S φ hm, ite_eq_right (List.not_mem_nil)]
  | cons i js ih =>
    obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
    rw [Connect326.quotientCombine, ha]
    change φ (D.defectAct (a i) (q i)) j + φ (Connect326.quotientCombine D a q js) j = _
    rw [hm, ih hn']
    change a i * φ (q i) j + _ = _
    rw [hq]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl, S.mul_one, ite_eq_right hnot, S.add_zero, ite_eq_left List.mem_cons_self]
    · rw [ite_eq_right h, S.mul_zero, S.zero_add]
      simp only [List.mem_cons, h, false_or]

include S in
theorem coker_independent (hp : D.Powers) {d : Nat} (h : D.CokerSize hp d) :
    ∃ q : Fin d → D.Defect, Connect326.Independent D 0 d q := by
  obtain ⟨φ, hφ, ha, hm⟩ := D.defect_coordinates hp h
  let e (i : Fin d) := fun j : Fin d => if j = i then (1:k) else 0
  let q := fun i => Classical.choose (hφ (e i))
  have hq : ∀ i j, φ (q i) j = if j = i then 1 else 0 :=
    fun i j => congrFun (Classical.choose_spec (hφ (e i))) j
  refine ⟨q, ?_⟩
  intro a hzero j
  have hj := D.coordinate_test S φ ha hm q hq a j (List.finRange d) (List.nodup_finRange d)
  rw [hzero, D.coordinates_origin S φ hm, ite_eq_left (List.mem_finRange j)] at hj
  exact hj.symm

/-- The one supplied chart detects the top image for every new N. -/
def range_chart {f : Nat} (b : D.Chart f) (R : Data k M) (hs : R.s = D.s)
    (ht : R.T = D.T) (ha : R.act = D.act) : Rank326.Coordinates R f where
  coord j x := b.chart x j
  mapZero j := congrFun b.chart_zero j
  mapAdd j x y := congrFun (b.chart_add x y) j
  mapAct j a x := by rw [ha]; exact congrFun (b.chart_act a x) j
  detectTop x h := by
    have he : b.chart (iter R.T (R.s-1) x) = (fun _ => 0) := funext h
    have hx : D.top (iter R.T (R.s-1) x) := by
      rw [ht, hs]
      exact ⟨x, rfl⟩
    exact (b.encode_chart hx).symm.trans ((congrArg b.encode he).trans b.encode_zero)

include S in
theorem range_upper (hz : ∀ x, D.act 0 x = 0) {d f : Nat} (b : D.Chart f)
    (h : D.Occurs d) : d ≤ f ∧ (D.r = 2 → D.s = 2 → 2*d ≤ f) := by
  obtain ⟨R, hr, hs, ht, ha, hp, hc⟩ := h
  obtain ⟨q, hq⟩ := R.coker_independent S hp hc
  let C := D.range_chart b R hs ht ha
  have hz' : ∀ x, R.act 0 x = 0 := by rw [ha]; exact hz
  exact ⟨Rank326.defect_bound R hz' S C q hq,
    fun hr' hs' => Rank326.square_defect_bound R hz' S C q hq
      (hr.trans hr') (hs.trans hs')⟩

omit [One k] [Neg k] in
theorem range_attain (hp : D.Powers) {d f : Nat} (b : D.Chart f)
    (hcap : d ≤ f) (hex : D.r = 2 → D.s = 2 → 2*d ≤ f) : D.Occurs d := by
  obtain ⟨R, hr, hs, ht, ha, φ, hi, hsurj, hadd, hact⟩ := D.select_range b d hcap hex
  have hp' : R.Powers := by
    unfold Powers
    rw [hr, hs]
    exact hp
  exact ⟨R, hr, hs, ht, ha, hp', R.coker_coordinates hp' φ hi hsurj hadd hact⟩

include S in
/-- Exact fixed-action range: for two involutions use two top coordinates
per defect coordinate, and otherwise use one. The quantified object is
the restriction cokernel of crossed maps, not a chosen independent family. -/
theorem fixed_action_range (hp : D.Powers) (hz : ∀ x, D.act 0 x = 0)
    {f : Nat} (b : D.Chart f) (d : Nat) :
    D.Occurs d ↔ (if D.r = 2 ∧ D.s = 2 then 2*d ≤ f else d ≤ f) := by
  constructor
  · intro h
    obtain ⟨hu, he⟩ := D.range_upper S hz b h
    split
    · rename_i hs
      exact he hs.1 hs.2
    · exact hu
  · intro h
    apply D.range_attain hp b
    · split at h <;> omega
    · intro hr hs
      rwa [ite_eq_left ⟨hr, hs⟩] at h

end Fixed.Data

#print axioms Fixed.Data.CokerSize
#print axioms Fixed.Data.Occurs
#print axioms Fixed.Data.defect_coordinates
#print axioms Fixed.Data.coker_coordinates
#print axioms Fixed.Data.coordinates_origin
#print axioms Fixed.Data.coordinate_test
#print axioms Fixed.Data.coker_independent
#print axioms Fixed.Data.range_chart
#print axioms Fixed.Data.range_upper
#print axioms Fixed.Data.range_attain
#print axioms Fixed.Data.fixed_action_range

/-! Ambient dimension bound for varying both nilpotent operators.
No coordinate chart of a top image is required. A single linear
embedding of the ambient space into n scalar coordinates suffices. -/
namespace Ambient326

variable {k M : Type} [Zero k] [One k] [Add k] [Mul k] [Neg k]
    [Zero M] [Add M] [Neg M] (D : Fixed.Data k M)

structure Embedding (n : Nat) where
  coord : M → Fin n → k
  injective : Function.Injective coord
  mapZero : coord 0 = fun _ => 0
  mapAdd : ∀ x y, coord (x + y) = fun j => coord x j + coord y j
  mapAct : ∀ a x, coord (D.act a x) = fun j => a * coord x j

def topCoordinates {n : Nat} (C : Embedding D n) : Rank326.Coordinates D n where
  coord j x := C.coord x j
  mapZero j := congrFun C.mapZero j
  mapAdd j x y := congrFun (C.mapAdd x y) j
  mapAct j a x := congrFun (C.mapAct a x) j
  detectTop _x h := C.injective ((funext h).trans C.mapZero.symm)

variable (hz : ∀ x, D.act 0 x = 0)

theorem independent_bound (S : Bound.Scalar k) {d n : Nat} (C : Embedding D n)
    (v : Fin d → M) (h : ∀ a : Fin d → k,
      Chains.combine (Connect326.space D 0 hz) a v (List.finRange d) = 0 →
      ∀ i, a i = 0) : d ≤ n := by
  let vNat : Nat → M := fun i => if h : i < d then v ⟨i,h⟩ else 0
  let mat : Nat → Nat → k := fun i j => if h : j < n then
    C.coord (vNat i) ⟨j,h⟩ else 0
  apply Bound.independent_bound S d n mat
  intro c hc i hi
  apply h (fun t => c t.val) _ ⟨i,hi⟩
  apply C.injective
  rw [C.mapZero]
  funext j
  have hv : (fun t : Fin d => vNat t.val) = v := by
    funext t
    simp only [vNat, t.isLt, dite_eq_left, Fin.eta]
  rw [← hv]
  change (topCoordinates D C).coord j (Chains.combine (Connect326.space D 0 hz)
    (fun t : Fin d => c t.val) (fun t : Fin d => vNat t.val) (List.finRange d)) = 0
  rw [Rank326.coord_combine D hz S (topCoordinates D C) j c vNat]
  simp only [topCoordinates]
  simpa only [mat, j.isLt, dite_eq_left, Fin.eta] using hc j.val j.isLt

omit [One k] [Add k] [Mul k] [Neg k] in
theorem combine_split {m n : Nat} (a : Fin (m+n) → k) (v : Fin m → M)
    (w : Fin n → M) :
    Chains.combine (Connect326.space D 0 hz) a (Fin.addCases v w) (List.finRange (m+n)) =
      Chains.combine (Connect326.space D 0 hz) (fun i => a (Fin.castAdd n i)) v (List.finRange m) +
      Chains.combine (Connect326.space D 0 hz) (fun i => a (Fin.natAdd m i)) w (List.finRange n) := by
  rw [Rank326.finRange_add, Rank326.combine_append D hz, Rank326.combine_map D hz,
    Rank326.combine_map D hz]
  simp only [Fin.addCases_left, Fin.addCases_right]

omit [One k] [Add k] [Mul k] [Neg k] in
theorem combine_cast {m n : Nat} (h : m = n) (a : Fin m → k) (v : Fin n → M) :
    Chains.combine (Connect326.space D 0 hz) a (fun i => v (Fin.cast h i)) (List.finRange m) =
      Chains.combine (Connect326.space D 0 hz) (fun i => a (Fin.cast h.symm i)) v (List.finRange n) := by
  cases h
  rfl

omit [Zero k] [One k] [Add k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D hz in
theorem rows_eq (m d : Nat) : (m+1)*d = d+m*d := by
  rw [Nat.succ_mul, Nat.add_comm]

/-- Enumerate blocks of d chain vectors in increasing power order. -/
def flatVectors (d : Nat) (v : Fin d → M) (offset : Nat) : (m : Nat) → Fin (m*d) → M
  | 0 => fun i => Fin.elim0 (Fin.cast (Nat.zero_mul d) i)
  | m+1 => fun i => Fin.addCases
      (fun j => Fixed.iter D.T offset (v j))
      (flatVectors d v (offset+1) m) (Fin.cast (rows_eq m d) i)

/-- Pull back an arbitrary coefficient family on the flat index to
    one row at a time. Coefficients outside the rows are zero. -/
def rows (d : Nat) : (m : Nat) → (Fin (m*d) → k) → Nat → Fin d → k
  | 0, _, _ => fun _ => 0
  | m+1, a, 0 => fun j => a (Fin.cast (rows_eq m d).symm (Fin.castAdd (m*d) j))
  | m+1, a, i+1 => rows d m
      (fun j => a (Fin.cast (rows_eq m d).symm (Fin.natAdd d j))) i

omit [One k] [Add k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D hz in
theorem rows_detect (d m : Nat) (a : Fin (m*d) → k)
    (h : ∀ i, i < m → ∀ j, rows d m a i j = 0) : ∀ t, a t = 0 := by
  induction m with
  | zero =>
    intro t
    exact Fin.elim0 (Fin.cast (Nat.zero_mul d) t)
  | succ m ih =>
    let a' := fun j : Fin (d+m*d) => a (Fin.cast (rows_eq m d).symm j)
    have hl : ∀ j : Fin d, a' (Fin.castAdd (m*d) j) = 0 :=
      fun j => h 0 (by omega) j
    have hr : ∀ j : Fin (m*d), a' (Fin.natAdd d j) = 0 := by
      apply ih
      intro i hi j
      exact h (i+1) (by omega) j
    intro t
    have e : a' (Fin.cast (rows_eq m d) t) = 0 :=
      Fin.addCases hl hr (Fin.cast (rows_eq m d) t)
    exact e

omit [One k] [Add k] [Mul k] [Neg k] in
theorem flat_relation (d : Nat) (v : Fin d → M) (m offset : Nat) (a : Fin (m*d) → k) :
    Chains.combine (Connect326.space D 0 hz) a (flatVectors D d v offset m) (List.finRange (m*d)) =
      Chains.vectorSum (Connect326.space D 0 hz) (Connect326.tMap D 0 hz)
        (List.finRange d) v (rows d m a) offset m := by
  induction m generalizing offset with
  | zero =>
    have h : List.finRange (0*d) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_finRange, Nat.zero_mul]
    rw [h]
    rfl
  | succ m ih =>
    rw [flatVectors, combine_cast D hz, combine_split D hz, Chains.vectorSum]
    change Chains.combine (Connect326.space D 0 hz)
      (fun j => a (Fin.cast (rows_eq m d).symm (Fin.castAdd (m*d) j)))
      (fun j => Fixed.iter D.T offset (v j)) (List.finRange d) +
      Chains.combine (Connect326.space D 0 hz)
        (fun j => a (Fin.cast (rows_eq m d).symm (Fin.natAdd d j)))
        (flatVectors D d v (offset+1) m) (List.finRange (m*d)) = _
    rw [ih]
    simp only [rows, Connect326.t_power]
    rfl

include hz in
theorem chain_ambient_bound (S : Bound.Scalar k) {d n : Nat} (C : Embedding D n)
    (q : Fin d → D.Defect) (hq : Connect326.Independent D 0 d q) : D.s*d ≤ n := by
  obtain ⟨R⟩ := Connect326.existsLiftFamily D d q
  apply independent_bound D hz S C (flatVectors D d R.v 0 D.s)
  intro a ha
  rw [flat_relation D hz] at ha
  apply rows_detect
  exact Chains.finiteChains (Connect326.space D 0 hz) (Connect326.nMap D 0 hz)
    (Connect326.tMap D 0 hz) D.s d R.u R.v
    (Connect326.toChains D 0 hz d q hq R) R.linked
    (fun x => (Connect326.t_power D 0 hz D.s x).trans (D.tNil x)) (rows d D.s a) ha

include hz in
theorem square_ambient_bound (S : Bound.Scalar k) {d n : Nat} (C : Embedding D n)
    (q : Fin d → D.Defect) (hq : Connect326.Independent D 0 d q)
    (hr : D.r = 2) (hs : D.s = 2) : 4*d ≤ n := by
  obtain ⟨R⟩ := Connect326.existsLiftFamily D d q
  let v : Fin ((d+d)+(d+d)) → M := Fin.addCases (Fin.addCases R.u R.v)
    (Fin.addCases (fun i => D.T (R.u i)) (fun i => D.T (R.v i)))
  have hb : (d+d)+(d+d) ≤ n := by
    apply independent_bound D hz S C v
    intro a ha i
    unfold v at ha
    rw [combine_split D hz, combine_split D hz, combine_split D hz] at ha
    obtain ⟨hu,hv,hTu,hTv⟩ := Connect326.finiteSquares D 0 hz d q hq R hr hs _ _ _ _ ha
    exact Fin.addCases (Fin.addCases hu hv) (Fin.addCases hTu hTv) i
  omega

end Ambient326

namespace Fixed.Data
variable {k M : Type} [Zero k] [One k] [Add k] [Mul k] [Neg k]
    [Zero M] [Add M] [Neg M] (D : Data k M)

theorem coker_ambient_bound (S : Bound.Scalar k) (hp : D.Powers)
    (hz : ∀ x, D.act 0 x = 0) {d n : Nat} (C : Ambient326.Embedding D n)
    (hc : D.CokerSize hp d) : D.s*d ≤ n ∧ (D.r = 2 → D.s = 2 → 4*d ≤ n) := by
  obtain ⟨q,hq⟩ := D.coker_independent S hp hc
  exact ⟨Ambient326.chain_ambient_bound D hz S C q hq,
    fun hr hs => Ambient326.square_ambient_bound D hz S C q hq hr hs⟩

theorem coker_ambient_floor (S : Bound.Scalar k) (hp : D.Powers)
    (hz : ∀ x, D.act 0 x = 0) {d n : Nat} (C : Ambient326.Embedding D n)
    (hc : D.CokerSize hp d) : d ≤ n / D.s ∧ (D.r = 2 → D.s = 2 → d ≤ n / 4) := by
  obtain ⟨h,h2⟩ := D.coker_ambient_bound S hp hz C hc
  refine ⟨?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by have := D.hs; omega)).2
    rwa [Nat.mul_comm]
  · intro hr hs
    omega

/-- Transport the ambient embedding while varying both operators, keeping
the module and scalar action fixed. This entails the universal upper cap
for any pair of commuting nilpotent operators of the given orders. -/
theorem varying_action_ambient_floor (S : Bound.Scalar k)
    (hz : ∀ x, D.act 0 x = 0) {n d : Nat} (C : Ambient326.Embedding D n)
    (R : Data k M) (hr : R.r = D.r) (hs : R.s = D.s) (ha : R.act = D.act)
    (hp : R.Powers) (hc : R.CokerSize hp d) :
    d ≤ n / D.s ∧ (D.r = 2 → D.s = 2 → d ≤ n / 4) := by
  let C' : Ambient326.Embedding R n := {
    coord := C.coord
    injective := C.injective
    mapZero := C.mapZero
    mapAdd := C.mapAdd
    mapAct := by intro a x; rw [ha]; exact C.mapAct a x }
  have hz' : ∀ x, R.act 0 x = 0 := by rw [ha]; exact hz
  obtain ⟨hb, hbe⟩ := R.coker_ambient_floor S hp hz' C' hc
  exact ⟨by rwa [hs] at hb, fun hr' hs' => hbe (hr.trans hr') (hs.trans hs')⟩

end Fixed.Data

#print axioms Ambient326.topCoordinates
#print axioms Ambient326.independent_bound
#print axioms Ambient326.combine_split
#print axioms Ambient326.combine_cast
#print axioms Ambient326.rows_eq
#print axioms Ambient326.flatVectors
#print axioms Ambient326.rows
#print axioms Ambient326.rows_detect
#print axioms Ambient326.flat_relation
#print axioms Ambient326.chain_ambient_bound
#print axioms Ambient326.square_ambient_bound
#print axioms Fixed.Data.coker_ambient_bound
#print axioms Fixed.Data.coker_ambient_floor
#print axioms Fixed.Data.varying_action_ambient_floor

/-!
Construction for varying both nilpotent operators. Use f complete
chains of length s, retaining all unused coordinates as zero blocks.
The only basis input is an ambient linear coordinate isomorphism.
-/
namespace Ambient326
open Fixed
variable {k M : Type} [Zero k] [One k] [Add k] [Mul k] [Neg k]
    [Zero M] [Add M] [Neg M] (D : Data k M)

structure Basis (n : Nat) extends Embedding D n where
  encode : (Fin n → k) → M
  coord_encode : ∀ v, coord (encode v) = v

namespace Basis
variable {n : Nat} (C : Basis D n)

omit [One k] [Neg k] in
theorem encode_coord (x : M) : C.encode (C.coord x) = x :=
  C.injective (C.coord_encode _)

omit [One k] [Neg k] in
theorem encode_zero : C.encode (fun _ => 0) = 0 :=
  C.injective ((C.coord_encode _).trans C.mapZero.symm)

omit [One k] [Neg k] in
theorem encode_add (v w : Fin n → k) :
    C.encode (fun i => v i + w i) = C.encode v + C.encode w := by
  apply C.injective
  rw [C.coord_encode, C.mapAdd, C.coord_encode, C.coord_encode]

omit [One k] [Neg k] in
theorem encode_act (a : k) (v : Fin n → k) :
    C.encode (fun i => a * v i) = D.act a (C.encode v) := by
  apply C.injective
  rw [C.coord_encode, C.mapAct, C.coord_encode]

end Basis

/- Truncated shifts, including a zeroth shift that erases the
unused tail; only positive powers of the basic shift are used. -/
omit [One k] [Add k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D in
def shift {s f n : Nat} (hc : s*f ≤ n) (m : Nat) (v : Fin n → k) : Fin n → k :=
  fun i => if h : i.val + m*f < s*f then v ⟨i.val + m*f, Nat.lt_of_lt_of_le h hc⟩ else 0

omit [One k] [Add k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D in
theorem shift_zero {s f n : Nat} (hc : s*f ≤ n) (m : Nat) :
    shift hc m (fun _ : Fin n => (0:k)) = fun _ => 0 := by
  funext i
  unfold shift
  split <;> rfl

omit [One k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D in
theorem shift_add {s f n : Nat} (hc : s*f ≤ n) (m : Nat)
    (h0 : (0:k)+0 = 0) (v w : Fin n → k) :
    shift hc m (fun i => v i + w i) = fun i => shift hc m v i + shift hc m w i := by
  funext i
  unfold shift
  split
  · rfl
  · exact h0.symm

omit [One k] [Add k] [Neg k] [Zero M] [Add M] [Neg M] D in
theorem shift_act {s f n : Nat} (hc : s*f ≤ n) (m : Nat)
    (h0 : ∀ a:k, a*0 = 0) (a:k) (v : Fin n → k) :
    shift hc m (fun i => a * v i) = fun i => a * shift hc m v i := by
  funext i
  unfold shift
  split
  · rfl
  · exact (h0 a).symm

omit [One k] [Add k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D in
theorem shift_comp {s f n : Nat} (hc : s*f ≤ n) (m l : Nat) (v : Fin n → k) :
    shift hc m (shift hc l v) = shift hc (m+l) v := by
  funext i
  have eq : i.val+m*f+l*f = i.val+(m+l)*f := by rw [Nat.add_mul, Nat.add_assoc]
  unfold shift
  by_cases h : i.val+m*f < s*f
  · rw [dite_eq_left h]
    simp only [eq]
  · rw [dite_eq_right h, dite_eq_right (show ¬ i.val+(m+l)*f < s*f by omega)]

omit [One k] [Add k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D in
theorem shift_full {s f n : Nat} (hc : s*f ≤ n) (v : Fin n → k) :
    shift hc s v = fun _ => 0 := by
  funext i
  unfold shift
  rw [dite_eq_right (show ¬ i.val+s*f < s*f by omega)]

omit [One k] [Add k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D in
theorem shift_iter {s f n : Nat} (hc : s*f ≤ n) (m : Nat) (v : Fin n → k) :
    iter (shift hc 1) (m+1) v = shift hc (m+1) v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iter, ih, shift_comp, Nat.add_comm 1]

omit [One k] [Add k] [Mul k] [Neg k] [Zero M] [Add M] [Neg M] D in
theorem top_shift_formula {s f n : Nat} (hs : 2 ≤ s) (hc : s*f ≤ n) (v : Fin n → k) :
    shift hc (s-1) v =
      padAt 0 (readAt (d := f) (t := (s-1)*f) (show (s-1)*f+f ≤ n by
          rw [← Nat.succ_mul]
          change (s-1+1)*f ≤ n
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)]) v) := by
  have hmul : (s-1)*f+f=s*f := by
    rw [← Nat.succ_mul]
    change (s-1+1)*f=s*f
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
  funext i
  unfold shift padAt readAt
  by_cases h : i.val < f
  · rw [dite_eq_left (show i.val+(s-1)*f<s*f by omega),
      dite_eq_left (show 0 ≤ i.val ∧ i.val-0<f by omega)]
    congr 1
    apply Fin.ext
    simp only [Nat.sub_zero, Nat.add_comm]
  · rw [dite_eq_right (show ¬ i.val+(s-1)*f<s*f by omega),
      dite_eq_right (show ¬ (0 ≤ i.val ∧ i.val-0<f) by omega)]

variable {n f : Nat} (C : Basis D n) (hc : D.s*f ≤ n)

def blockT (x : M) : M := C.encode (shift hc 1 (C.coord x))

theorem blockT_add (S : Bound.Scalar k) (x y : M) :
    blockT D C hc (x+y) = blockT D C hc x + blockT D C hc y := by
  unfold blockT
  rw [C.mapAdd, shift_add hc _ (S.zero_add 0), C.encode_add]

omit [One k] [Neg k] in
theorem blockT_zero :
    blockT D C hc 0 = 0 := by
  unfold blockT
  rw [C.mapZero, shift_zero, C.encode_zero]

theorem blockT_act (S : Bound.Scalar k) (a : k) (x : M) :
    blockT D C hc (D.act a x) = D.act a (blockT D C hc x) := by
  unfold blockT
  rw [C.mapAct, shift_act hc _ S.mul_zero, C.encode_act]

omit [One k] [Neg k] in
theorem blockT_iter (m : Nat) (x : M) :
    C.coord (iter (blockT D C hc) m x) = iter (shift hc 1) m (C.coord x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iter, blockT, C.coord_encode, ih, iter]

omit [One k] [Neg k] in
theorem blockT_nil (x : M) : iter (blockT D C hc) D.s x = 0 := by
  have hs : D.s = D.s-1+1 := by have := D.hs; omega
  apply C.injective
  rw [C.mapZero, blockT_iter]
  calc
    iter (shift hc 1) D.s (C.coord x) =
        iter (shift hc 1) (D.s-1+1) (C.coord x) := congrArg (fun j => iter (shift hc 1) j (C.coord x)) hs
    _ = shift hc (D.s-1+1) (C.coord x) := shift_iter hc _ _
    _ = shift hc D.s (C.coord x) := congrArg (fun j => shift hc j (C.coord x)) hs.symm
    _ = _ := shift_full hc _

def blockModel (S : Bound.Scalar k) : Data k M := {
  D with
  N := fun _ => 0
  T := blockT D C hc
  nNil := fun x => by
    have hr : D.r = D.r-1+1 := by have := D.hr; omega
    rw [hr, iter]
  tNil := blockT_nil D C hc
  NT := fun _ => (blockT_zero D C hc).symm
  N_add := fun _ _ => (D.zero_add 0).symm
  N_zero := rfl
  N_act := fun a _ => (D.act_zero a).symm
  T_add := blockT_add D C hc S
  T_zero := blockT_zero D C hc
  T_act := blockT_act D C hc S
}

include hc in
omit [Zero k] [One k] [Add k] [Mul k] [Neg k] in
theorem blockCapacity : (D.s-1)*f + f ≤ n := by
  have hs : D.s-1+1=D.s := by have := D.hs; omega
  rw [← Nat.succ_mul]
  change (D.s-1+1)*f ≤ n
  rwa [hs]

include hc in
omit [Zero k] [One k] [Add k] [Mul k] [Neg k] in
theorem frontCapacity : 0+f ≤ n := by
  have h := blockCapacity D hc
  omega

omit [One k] [Neg k] in
theorem block_top (x : M) :
    C.coord (iter (blockT D C hc) (D.s-1) x) =
      padAt 0 (readAt (blockCapacity D hc) (C.coord x)) := by
  have hs : D.s-1 = D.s-2+1 := by have := D.hs; omega
  rw [blockT_iter]
  calc
    iter (shift hc 1) (D.s-1) (C.coord x) =
        iter (shift hc 1) (D.s-2+1) (C.coord x) := congrArg (fun j => iter (shift hc 1) j (C.coord x)) hs
    _ = shift hc (D.s-2+1) (C.coord x) := shift_iter hc _ _
    _ = shift hc (D.s-1) (C.coord x) := congrArg (fun j => shift hc j (C.coord x)) hs.symm
    _ = _ := top_shift_formula D.hs hc _

def blockChart (S : Bound.Scalar k) : (blockModel D C hc S).Chart f where
  chart x := readAt (frontCapacity D hc) (C.coord x)
  encode v := C.encode (padAt 0 v)
  chart_zero := by rw [C.mapZero]; rfl
  chart_add x y := by rw [C.mapAdd]; rfl
  chart_act a x := by
    change readAt _ (C.coord (D.act a x)) = _
    rw [C.mapAct]
    rfl
  encode_zero := by rw [padAt_zero, C.encode_zero]
  encode_add v w := by rw [padAt_add _ (S.zero_add 0), C.encode_add]
  encode_act a v := by
    change C.encode (padAt _ (fun i => a*v i)) = D.act a _
    rw [padAt_mul _ S.mul_zero, C.encode_act]
  chart_encode v := by rw [C.coord_encode, readAt_padAt]
  encode_top v := by
    refine ⟨C.encode (padAt ((D.s-1)*f) v), ?_⟩
    apply C.injective
    change C.coord (C.encode (padAt 0 v)) =
      C.coord (iter (blockT D C hc) (D.s-1) (C.encode (padAt ((D.s-1)*f) v)))
    rw [C.coord_encode, block_top D C hc, C.coord_encode, readAt_padAt]
  encode_chart := by
    rintro x ⟨y, rfl⟩
    apply C.injective
    change C.coord (C.encode (padAt 0 (readAt _
      (C.coord (iter (blockT D C hc) (D.s-1) y))))) =
      C.coord (iter (blockT D C hc) (D.s-1) y)
    rw [C.coord_encode, block_top D C hc, readAt_padAt]
  zero_add_zero := S.zero_add 0
  mul_zero := S.mul_zero

end Ambient326

namespace Fixed.Data
variable {k M : Type} [Zero k] [One k] [Add k] [Mul k] [Neg k]
    [Zero M] [Add M] [Neg M] (D : Data k M)

/-- Both operators may change, but the module and orders stay fixed. -/
def VaryOccurs (d : Nat) : Prop :=
  ∃ R : Data k M, R.r = D.r ∧ R.s = D.s ∧ R.act = D.act ∧
    ∃ hp : R.Powers, R.CokerSize hp d

theorem varying_action_attain (S : Bound.Scalar k) (hp : D.Powers)
    {n d : Nat} (C : Ambient326.Basis D n)
    (hcap : D.s*d ≤ n) (hex : D.r=2 → D.s=2 → 4*d ≤ n) :
    D.VaryOccurs d := by
  let f := if D.r=2 ∧ D.s=2 then 2*d else d
  have hc : D.s*f ≤ n := by
    unfold f
    split
    · rename_i h
      rw [h.2]
      have hb := hex h.1 h.2
      omega
    · exact hcap
  have hf : d ≤ f := by
    unfold f
    split <;> omega
  have he : D.r=2 → D.s=2 → 2*d ≤ f := by
    intro hr hs
    unfold f
    rw [ite_eq_left ⟨hr, hs⟩]
    exact Nat.le_refl _
  let R := Ambient326.blockModel D C hc S
  have hp' : R.Powers := hp
  have he' : R.r=2 → R.s=2 → 2*d≤f := he
  obtain ⟨W, hr, hs, _, ha, hpW, hW⟩ :=
    R.range_attain hp' (Ambient326.blockChart D C hc S) hf he'
  exact ⟨W, hr, hs, ha, hpW, hW⟩

/-- Exact varying-action range on a supplied n-dimensional coordinate
space, formulated in terms of the actual restriction cokernel. -/
theorem varying_action_range (S : Bound.Scalar k) (hp : D.Powers)
    (hz : ∀ x, D.act 0 x = 0) {n : Nat}
    (C : Ambient326.Basis D n) (d : Nat) :
    D.VaryOccurs d ↔
      (if D.r=2 ∧ D.s=2 then d ≤ n/4 else d ≤ n/D.s) := by
  constructor
  · rintro ⟨R, hr, hs, ha, hp', hc⟩
    obtain ⟨h, he⟩ := D.varying_action_ambient_floor S hz C.toEmbedding R hr hs ha hp' hc
    split
    · rename_i hb
      exact he hb.1 hb.2
    · exact h
  · intro h
    apply D.varying_action_attain S hp C
    · split at h
      · rename_i hb
        rw [hb.2]
        omega
      · have hpos : 0 < D.s := by have := D.hs; omega
        have e := (Nat.le_div_iff_mul_le hpos).mp h
        rwa [Nat.mul_comm] at e
    · intro hr hs
      rw [ite_eq_left ⟨hr, hs⟩] at h
      omega

end Fixed.Data

#print axioms Ambient326.Basis.encode_coord
#print axioms Ambient326.Basis.encode_zero
#print axioms Ambient326.Basis.encode_add
#print axioms Ambient326.Basis.encode_act
#print axioms Ambient326.shift
#print axioms Ambient326.shift_zero
#print axioms Ambient326.shift_add
#print axioms Ambient326.shift_act
#print axioms Ambient326.shift_comp
#print axioms Ambient326.shift_full
#print axioms Ambient326.shift_iter
#print axioms Ambient326.top_shift_formula
#print axioms Ambient326.blockT
#print axioms Ambient326.blockT_add
#print axioms Ambient326.blockT_zero
#print axioms Ambient326.blockT_act
#print axioms Ambient326.blockT_iter
#print axioms Ambient326.blockT_nil
#print axioms Ambient326.blockModel
#print axioms Ambient326.blockCapacity
#print axioms Ambient326.frontCapacity
#print axioms Ambient326.block_top
#print axioms Ambient326.blockChart
#print axioms Fixed.Data.VaryOccurs
#print axioms Fixed.Data.varying_action_attain
#print axioms Fixed.Data.varying_action_range
