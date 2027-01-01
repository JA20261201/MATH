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
