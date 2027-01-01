import Std

/-!
The endpoint equations in the tensor resolution in characteristic two.

The block computations use only zero, copying and testing coordinates.
Thus A may be any type with a distinguished element z. In the application
it is the coefficient field, z = 0. Indices start at zero. We do not
formalize the resolution comparison or the decomposition into blocks.
-/

namespace Zigzag

variable {U V : Type}

/-- With first entry u, take exactly m steps, ending in the kernel of T.
The independent initial equation N u = v is imposed in Eligible. -/
def Lift (N T : U → V) (v : V) : Nat → U → Prop
  | 0, u => T u = v
  | m + 1, u => ∃ w, N w = T u ∧ Lift N T v m w

def Eligible (N T : U → V) (v : V) (u : U) : Prop :=
  N u = v ∧ ∃ w, N w = T u

/-- Equivalence to the simultaneous equations with both endpoints visible.
The entries of x past m are irrelevant. -/
theorem endpoints (N T : U → V) (v : V) (m : Nat) (u : U) :
    Lift N T v m u ↔
      ∃ x : Nat → U, x 0 = u ∧ (∀ j < m, N (x (j+1)) = T (x j)) ∧ T (x m) = v := by
  induction m generalizing u with
  | zero =>
    constructor
    · intro h
      exact ⟨fun _ => u, rfl, by intro j hj; omega, h⟩
    · rintro ⟨x, h, _, e⟩
      rw [← h]
      exact e
  | succ m ih =>
    constructor
    · rintro ⟨w, hw, hl⟩
      obtain ⟨y, hy, step, ht⟩ := (ih w).mp hl
      refine ⟨fun j => Nat.casesOn j u y, rfl, ?_, ht⟩
      intro j hj
      cases j with
      | zero => exact (congrArg N hy).trans hw
      | succ i => exact step i (by omega)
    · rintro ⟨x, hx, step, ht⟩
      refine ⟨x 1, (step 0 (by omega)).trans (congrArg T hx), (ih (x 1)).mpr ?_⟩
      exact ⟨fun j => x (j+1), rfl, fun j h => step (j+1) (by omega), ht⟩

theorem extend (N T : U → V) (v : V) (o : U) (hn : N o = v) (ht : T o = v)
    (m : Nat) (u : U) (h : Lift N T v m u) : Lift N T v (m+1) u := by
  induction m generalizing u with
  | zero => exact ⟨o, hn.trans (Eq.symm h), ht⟩
  | succ m ih =>
    obtain ⟨w, hw, hl⟩ := h
    exact ⟨w, hw, ih w hl⟩

/-- When a block acts on U × V with image in V, dropping the second
coordinate does not change the extension equations. -/
def down (o : U) (P : U → V) (x : U × V) : U × V := (o, P x.1)

theorem downLift (o : U) (N T : U → V) (v : V) (m : Nat) (x : U × V) :
    Lift (down o N) (down o T) (o,v) m x ↔ Lift N T v m x.1 := by
  induction m generalizing x with
  | zero => simp [Lift, down]
  | succ m ih =>
    constructor
    · rintro ⟨w, hw, hl⟩
      exact ⟨w.1, congrArg Prod.snd hw, (ih w).mp hl⟩
    · rintro ⟨w, hw, hl⟩
      exact ⟨(w,v), congrArg (fun y => (o,y)) hw, (ih (w,v)).mpr hl⟩

theorem downEligible (o : U) (N T : U → V) (v : V) (x : U × V) :
    Eligible (down o N) (down o T) (o,v) x ↔ Eligible N T v x.1 := by
  constructor
  · rintro ⟨hn, w, hw⟩
    exact ⟨congrArg Prod.snd hn, w.1, congrArg Prod.snd hw⟩
  · rintro ⟨hn, w, hw⟩
    exact ⟨congrArg (fun y => (o,y)) hn, (w,v), congrArg (fun y => (o,y)) hw⟩

theorem zeroLift (N T : U → V) (v : V) (o : U) (hn : N o = v) (ht : T o = v)
    (m : Nat) : Lift N T v m o := by
  induction m with
  | zero => exact ht
  | succ m ih => exact extend N T v o hn ht m o ih

theorem injectiveLift (N T : U → V) (v : V) (o : U) (hn : N o = v)
    (ht : T o = v) (inj : ∀ x y, N x = N y → x = y)
    (m : Nat) (u : U) (e : Eligible N T v u) : Lift N T v m u := by
  rw [inj u o (e.1.trans hn.symm)]
  exact zeroLift N T v o hn ht m

variable {A : Type} {l : Nat}

abbrev Vec (A : Type) (n : Nat) := Fin n → A

def zeros (z : A) (n : Nat) : Vec A n := fun _ => z

/-- Right singular pencil [I 0], [0 I]. -/
def rN (u : Vec A (l+1)) : Vec A l := fun i => u i.castSucc
def rT (u : Vec A (l+1)) : Vec A l := fun i => u i.succ

def shift (z : A) (u : Vec A (l+1)) : Vec A (l+1) :=
  fun i => if h : i.val < l then u ⟨i.val + 1, by omega⟩ else z

theorem shiftStep (z : A) (u : Vec A (l+1)) : rN (shift z u) = rT u := by
  funext i
  simp only [rN, rT, shift, Fin.val_castSucc, dite_eq_left i.isLt]
  rfl

theorem rightEligible (z : A) (u : Vec A (l+1)) :
    Eligible rN rT (zeros z l) u ↔ ∀ i : Fin (l+1), i.val < l → u i = z := by
  constructor
  · intro e i h
    exact congrFun e.1 ⟨i.val, h⟩
  · intro h
    exact ⟨funext fun i => h i.castSucc i.isLt, shift z u, shiftStep z u⟩

/-- Stronger than the local result: for arbitrary starting vectors, the
coordinates strictly to the right of index m are precisely the obstruction. -/
theorem rightTail (z : A) (m : Nat) (u : Vec A (l+1)) :
    Lift rN rT (zeros z l) m u ↔ ∀ i : Fin (l+1), m < i.val → u i = z := by
  induction m generalizing u with
  | zero =>
    constructor
    · intro h i hi
      let j : Fin l := ⟨i.val-1, by omega⟩
      have he : j.succ = i := Fin.ext (by simp only [j, Fin.val_succ]; omega)
      rw [← he]
      exact congrFun (show rT u = zeros z l from h) j
    · intro h
      exact funext fun i => h i.succ (by simp)
  | succ m ih =>
    constructor
    · rintro ⟨w, hw, hl⟩ i hi
      let j : Fin l := ⟨i.val-1, by omega⟩
      have he : j.succ = i := Fin.ext (by simp only [j, Fin.val_succ]; omega)
      rw [← he]
      exact (congrFun hw j).symm.trans ((ih w).mp hl j.castSucc
        (by simp only [j, Fin.val_castSucc]; omega))
    · intro h
      refine ⟨shift z u, shiftStep z u, (ih _).mpr ?_⟩
      intro i hi
      unfold shift
      split
      · exact h _ (by simp; omega)
      · rfl

theorem rightLift (z : A) (m : Nat) (u : Vec A (l+1))
    (e : Eligible rN rT (zeros z l) u) :
    Lift rN rT (zeros z l) m u ↔ l ≤ m ∨ u (Fin.last l) = z := by
  rw [rightTail]
  constructor
  · intro h
    by_cases hm : l ≤ m
    · exact Or.inl hm
    · exact Or.inr (h (Fin.last l) (by simp; omega))
  · intro h i hi
    by_cases hlt : i.val < l
    · exact (rightEligible z u).mp e i hlt
    · have he : i = Fin.last l := Fin.ext (by simp; omega)
      rw [he]
      exact h.resolve_left (by omega)

/-- Every last coordinate occurs, and the nonzero ones lift for the
first time at the prescribed length l. -/
def tailVec (l : Nat) (z a : A) : Vec A (l+1) :=
  fun i => if i.val = l then a else z

theorem rightDelay (l m : Nat) (z a : A) (ha : a ≠ z) :
    Eligible rN rT (zeros z l) (tailVec l z a) ∧
    (Lift rN rT (zeros z l) m (tailVec l z a) ↔ l ≤ m) := by
  have e : Eligible rN rT (zeros z l) (tailVec l z a) := by
    rw [rightEligible]
    intro i hi
    simp [tailVec, Nat.ne_of_lt hi]
  refine ⟨e, ?_⟩
  rw [rightLift z m _ e]
  simp [tailVec, ha]

/-- Square nilpotent pencil (J_(l+1)(0), I). -/
theorem shiftKernel (z : A) (u : Vec A (l+1)) :
    shift z u = zeros z (l+1) ↔ ∀ i : Fin (l+1), 0 < i.val → u i = z := by
  constructor
  · intro h
    refine (rightTail z 0 u).mp ?_
    have hn := shiftStep z u
    rw [h] at hn
    exact hn.symm
  · intro h
    funext i
    unfold shift
    split
    · exact h _ (by simp)
    · rfl

theorem shiftImage (z : A) (u : Vec A (l+1)) :
    (∃ w, shift z w = u) ↔ u (Fin.last l) = z := by
  constructor
  · rintro ⟨w, rfl⟩
    simp [shift]
  · intro h
    refine ⟨fun i => u ⟨i.val-1, by omega⟩, ?_⟩
    funext i
    unfold shift
    split
    · simp
    · have he : i = Fin.last l := Fin.ext (by simp; omega)
      exact (he ▸ h.symm : z = u i)

theorem squareEligible (z : A) (u : Vec A (l+1)) :
    Eligible (shift z) id (zeros z (l+1)) u ↔
      (∀ i : Fin (l+1), 0 < i.val → u i = z) ∧ u (Fin.last l) = z := by
  exact and_congr (shiftKernel z u) (shiftImage z u)

/-- Since T is the identity on the top, the endpoint test forces the
last top to vanish; the equations then force every earlier top to vanish. -/
theorem squareLift (z : A) (m : Nat) (u : Vec A (l+1)) :
    Lift (shift z) id (zeros z (l+1)) m u ↔ u = zeros z (l+1) := by
  have hz : shift z (zeros z (l+1)) = zeros z (l+1) :=
    (shiftKernel z _).mpr (fun _ _ => rfl)
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    constructor
    · rintro ⟨w, hw, hl⟩
      rw [(ih w).mp hl] at hw
      exact hw.symm.trans hz
    · rintro rfl
      exact zeroLift (shift z) id _ _ hz rfl _

def headVec (l : Nat) (z a : A) : Vec A (l+1) :=
  fun i => if i.val = 0 then a else z

/-- A nonzero first coordinate gives a permanent defect precisely for
square sizes at least two. Size one is excluded by eligibility. -/
theorem squareDelay (l m : Nat) (z a : A) (ha : a ≠ z) :
    (Eligible (shift z) id (zeros z (l+1)) (headVec l z a) ↔ 0 < l) ∧
    ¬ Lift (shift z) id (zeros z (l+1)) m (headVec l z a) := by
  rw [squareEligible, squareLift]
  have h : ∀ i : Fin (l+1), 0 < i.val → headVec l z a i = z := by
    intro i hi
    simp [headVec, Nat.ne_of_gt hi]
  constructor
  · rw [and_iff_right h]
    by_cases hl : l = 0
    · simp [headVec, hl, ha]
    · simp [headVec, hl, Nat.pos_of_ne_zero hl]
  · intro he
    have hx := congrFun he (⟨0, by omega⟩ : Fin (l+1))
    simp [headVec, zeros, ha] at hx

/-- Components can be treated simultaneously for a family of blocks.
For finite index type these are the direct-sum equations. -/
theorem familyLift {I : Type} {X Y : I → Type} (N T : ∀ i, X i → Y i)
    (v : ∀ i, Y i) (m : Nat) (u : ∀ i, X i) :
    Lift (fun x i => N i (x i)) (fun x i => T i (x i)) v m u ↔
      ∀ i, Lift (N i) (T i) (v i) m (u i) := by
  induction m generalizing u with
  | zero =>
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  | succ m ih =>
    constructor
    · rintro ⟨w, hw, hl⟩ i
      exact ⟨w i, congrFun hw i, (ih w).mp hl i⟩
    · intro h
      simp only [Lift] at h
      let w := fun i => Classical.choose (h i)
      have hw := fun i => Classical.choose_spec (h i)
      exact ⟨w, funext fun i => (hw i).1, (ih w).mpr fun i => (hw i).2⟩

end Zigzag

#print axioms Zigzag.endpoints
#print axioms Zigzag.extend
#print axioms Zigzag.downLift
#print axioms Zigzag.downEligible
#print axioms Zigzag.zeroLift
#print axioms Zigzag.injectiveLift
#print axioms Zigzag.shiftStep
#print axioms Zigzag.rightEligible
#print axioms Zigzag.rightTail
#print axioms Zigzag.rightLift
#print axioms Zigzag.rightDelay
#print axioms Zigzag.shiftKernel
#print axioms Zigzag.shiftImage
#print axioms Zigzag.squareEligible
#print axioms Zigzag.squareLift
#print axioms Zigzag.squareDelay
#print axioms Zigzag.familyLift
