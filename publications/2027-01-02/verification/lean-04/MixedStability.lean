import Std

namespace MixedStability

-- The shared-complement argument in Proposition prop:additive of
-- 2612.13382v1: a full independent family must be charged even if
-- its image under the mixed-coordinate quotient map vanishes.
-- We use only operations and laws needed for linear combinations.
structure Scalars (K : Type) where
  zero : K
  neg : K → K

structure Space (sc : Scalars K) (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : K → V → V
  zero_add : ∀ v, add zero v = v
  add_zero : ∀ v, add v zero = v
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_eq_zero_right : ∀ u v, add u v = zero → v = neg u
  neg_zero : neg zero = zero
  neg_add : ∀ u v, neg (add u v) = add (neg u) (neg v)
  smul_zero_coeff : ∀ v, smul sc.zero v = zero
  smul_neg_coeff : ∀ a v, smul (sc.neg a) v = neg (smul a v)

structure LinearMap (sc : Scalars K) (A : Space sc V) (B : Space sc W) where
  map : V → W
  map_zero : map A.zero = B.zero
  map_add : ∀ u v, map (A.add u v) = B.add (map u) (map v)
  map_smul : ∀ a v, map (A.smul a v) = B.smul a (map v)

variable {K V W Z : Type} {sc : Scalars K}

def comb (A : Space sc V) (v : Nat → V) (c : Nat → K) : Nat → V
  | 0 => A.zero
  | n+1 => A.add (comb A v c n) (A.smul (c n) (v n))

def Independent (A : Space sc V) (v : Nat → V) (n : Nat) : Prop :=
  ∀ c, comb A v c n = A.zero → ∀ i, i < n → c i = sc.zero

def InSpan (A : Space sc V) (v : Nat → V) (n : Nat) (x : V) : Prop :=
  ∃ c, comb A v c n = x

def join (n : Nat) (w l : Nat → V) (i : Nat) : V :=
  if i < n then w i else l (i-n)

theorem comb_congr (A : Space sc V) (v w : Nat → V) (c : Nat → K) (n : Nat)
    (h : ∀ i, i < n → v i = w i) : comb A v c n = comb A w c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change A.add (comb A v c n) (A.smul (c n) (v n)) =
      A.add (comb A w c n) (A.smul (c n) (w n))
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem comb_zero_coeff (A : Space sc V) (v : Nat → V) (c : Nat → K) (n : Nat)
    (h : ∀ i, i < n → c i = sc.zero) : comb A v c n = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change A.add (comb A v c n) (A.smul (c n) (v n)) = A.zero
    rw [ih (fun i hi => h i (by omega)), h n (by omega),
        A.smul_zero_coeff, A.add_zero]

theorem comb_neg (A : Space sc V) (v : Nat → V) (c : Nat → K) (n : Nat) :
    comb A v (fun i => sc.neg (c i)) n = A.neg (comb A v c n) := by
  induction n with
  | zero => exact A.neg_zero.symm
  | succ n ih =>
    change A.add (comb A v (fun i => sc.neg (c i)) n) (A.smul (sc.neg (c n)) (v n)) =
      A.neg (A.add (comb A v c n) (A.smul (c n) (v n)))
    rw [ih, A.smul_neg_coeff, A.neg_add]

theorem map_comb (A : Space sc V) (B : Space sc W) (F : LinearMap sc A B)
    (v : Nat → V) (c : Nat → K) (n : Nat) :
    F.map (comb A v c n) = comb B (fun i => F.map (v i)) c n := by
  induction n with
  | zero => exact F.map_zero
  | succ n ih =>
    change F.map (A.add (comb A v c n) (A.smul (c n) (v n))) =
      B.add (comb B (fun i => F.map (v i)) c n) (B.smul (c n) (F.map (v n)))
    rw [F.map_add, F.map_smul, ih]

theorem split_comb (A : Space sc V) (w l : Nat → V) (c : Nat → K) (n m : Nat) :
    comb A (join n w l) c (n+m) =
      A.add (comb A w c n) (comb A l (fun i => c (n+i)) m) := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, comb, A.add_zero]
    apply comb_congr
    intro i hi
    simp [join, hi]
  | succ m ih =>
    change A.add (comb A (join n w l) c (n+m)) (A.smul (c (n+m)) (join n w l (n+m))) =
      A.add (comb A w c n) (A.add (comb A l (fun i => c (n+i)) m)
                                  (A.smul (c (n+m)) (l m)))
    have hj : join n w l (n+m) = l m := by
      simp only [join, ite_eq_right (show ¬ (n+m < n) by omega)]
      rw [show n+m-n=m by omega]
    rw [ih, hj, A.add_assoc]

-- Genuine shared-complement lemma: W itself is independent; lifts of
-- an independent family in Phi(V) have independent images; the two
-- images have trivial span intersection. Their concatenation is
-- independent in the original complement, even when map W is zero.
theorem full_span_charge (A : Space sc V) (B : Space sc Z) (F : LinearMap sc A B)
    (w l : Nat → V) (n m : Nat)
    (hw : Independent A w n)
    (hl : Independent B (fun i => F.map (l i)) m)
    (hdisj : ∀ x,
      InSpan B (fun i => F.map (w i)) n x →
      InSpan B (fun i => F.map (l i)) m x → x = B.zero) :
    Independent A (join n w l) (n+m) := by
  intro coeff hzero
  have hs := split_comb A w l coeff n m
  rw [hs] at hzero
  have hz : B.add
      (comb B (fun i => F.map (w i)) coeff n)
      (comb B (fun i => F.map (l i)) (fun i => coeff (n+i)) m) = B.zero := by
    have h := congrArg F.map hzero
    rwa [F.map_add, map_comb, map_comb, F.map_zero] at h
  have hneg := B.add_eq_zero_right _ _ hz
  have hshared : comb B (fun i => F.map (l i)) (fun i => coeff (n+i)) m =
      B.zero := by
    apply hdisj
    · exact ⟨fun i => sc.neg (coeff i),
        (comb_neg B (fun i => F.map (w i)) coeff n).trans hneg.symm⟩
    · exact ⟨fun i => coeff (n+i), rfl⟩
  have hcl := hl (fun i => coeff (n+i)) hshared
  have hleft : comb A w coeff n = A.zero := by
    rw [comb_zero_coeff A l _ m hcl, A.add_zero] at hzero
    exact hzero
  have hcw := hw coeff hleft
  intro i hi
  by_cases h : i < n
  · exact hcw i h
  · have hh : i-n < m := by omega
    have hc := hcl (i-n) hh
    rw [show n+(i-n)=i by omega] at hc
    exact hc

-- Abstract dimension bound, a standard external fact of finite-dimensional
-- linear algebra when instantiated by the actual full row complement.
-- The independence of the combined family is PROVED above, not assumed.
theorem shared_complement_dimension
    (A : Space sc V) (B : Space sc Z) (F : LinearMap sc A B)
    (w l : Nat → V) (n m dim : Nat)
    (hdim : ∀ f k, Independent A f k → k ≤ dim)
    (hw : Independent A w n)
    (hl : Independent B (fun i => F.map (l i)) m)
    (hdisj : ∀ x,
      InSpan B (fun i => F.map (w i)) n x →
      InSpan B (fun i => F.map (l i)) m x → x = B.zero) :
    n+m ≤ dim :=
  hdim _ _ (full_span_charge A B F w l n m hw hl hdisj)

-- Instantiate the preceding proof with:
--   dim = k_B - p_B, n = dim(W), m = rank(Phi restricted to V_B^S),
--   axes = number of coordinate axes contained in L,
--   t_C = genuine surplus from the second origin.
-- The construction of W, Phi, the independent lifts, and the geometric
-- rank estimates are external here. Crucially the bound on their sum
-- is derived rather than postulated, and no injectivity of F on W is used.
theorem exact_additive_joint_capacity
    (A : Space sc V) (B : Space sc Z) (F : LinearMap sc A B)
    (w l : Nat → V) (n m dim kB pB qB tC axes hA : Nat)
    (hdim : ∀ f k, Independent A f k → k ≤ dim)
    (hw : Independent A w n)
    (hl : Independent B (fun i => F.map (l i)) m)
    (hdisj : ∀ x,
      InSpan B (fun i => F.map (w i)) n x →
      InSpan B (fun i => F.map (l i)) m x → x = B.zero)
    (hcomp : dim+pB=kB) (hW : tC ≤ n)
    (hPhi : qB ≤ m+axes) (haxes : axes ≤ hA) :
    pB+qB+tC ≤ kB+hA := by
  have h := shared_complement_dimension A B F w l n m dim hdim hw hl hdisj
  omega

-- Signed version of Proposition prop:additive, with the two genuine
-- surpluses represented as p_X + q_X - k_X in the integers. The
-- inequality on n is automatic whenever the second surplus is negative.
-- No sign hypothesis is made on either surplus.
theorem exact_additive_joint_capacity_int
    (A : Space sc V) (B : Space sc Z) (F : LinearMap sc A B)
    (w l : Nat → V) (n m dim kB pB qB kC pC qC axes hA : Nat)
    (hdim : ∀ f k, Independent A f k → k ≤ dim)
    (hw : Independent A w n)
    (hl : Independent B (fun i => F.map (l i)) m)
    (hdisj : ∀ x,
      InSpan B (fun i => F.map (w i)) n x →
      InSpan B (fun i => F.map (l i)) m x → x = B.zero)
    (hcomp : dim+pB=kB)
    (hW : (pC : Int)+(qC : Int)-(kC : Int) ≤ (n : Int))
    (hPhi : qB ≤ m+axes) (haxes : axes ≤ hA) :
    ((pB : Int)+(qB : Int)-(kB : Int))+
      ((pC : Int)+(qC : Int)-(kC : Int)) ≤ (hA : Int) := by
  have h := shared_complement_dimension A B F w l n m dim hdim hw hl hdisj
  omega

-- The easy nonpositive-surplus cases in the published proposition use
-- an independent crossing bound, without constructing the mixed rows.
theorem joint_capacity_nonpositive (tB tC hA : Int)
    (hB : tB ≤ hA) (hC : tC ≤ hA)
    (h : tB ≤ 0 ∨ tC ≤ 0) : tB+tC ≤ hA := by
  rcases h with h | h <;> omega

-- Rank-perturbation bookkeeping from Lemma lem:loss, with unbounded
-- signed defects and arbitrary lists of genuine local rank losses.
-- A perturbation step need only supply the retained-space and pairing
-- dimensions and the new full rank bound; all sign arithmetic is proved.
structure CutData where
  a : Int
  b : Int
  rho : Int
  k : Int

def defect (X : CutData) : Int := X.a+X.b-X.rho-X.k

-- The new full pairing rank may INCREASE. Only its restriction to
-- retained pure spaces has rank at most the old pairing. Extending
-- those spaces adds at most the number of new dimensions to pairing rank.
def RankPerturbation (X Y : CutData) (e : Int) : Prop :=
  0 ≤ e ∧ Y.k ≤ X.k+e ∧
  ∃ (a0 b0 rho0 : Int),
    X.a-e ≤ a0 ∧ X.b-e ≤ b0 ∧ rho0 ≤ X.rho ∧
    a0 ≤ Y.a ∧ b0 ≤ Y.b ∧
    Y.rho ≤ rho0+(Y.a-a0)+(Y.b-b0)

theorem defect_loss (X Y : CutData) (e : Int)
    (h : RankPerturbation X Y e) : defect X ≤ defect Y+3*e := by
  obtain ⟨he, hk, a0, b0, rho0, ha, hb, hpair, ha', hb', hy⟩ := h
  unfold defect
  omega

-- The independent-coordinate retention direction of Lemma lem:loss:
-- selected subsets may shrink, rather than being presumed unchanged.
structure SelectionData where
  p : Int
  q : Int
  k : Int
  h : Int

def surplus (X : SelectionData) : Int := X.p+X.q-X.k

def SelectionPerturbation (X Y : SelectionData) (e : Int) : Prop :=
  0 ≤ e ∧ X.p-e ≤ Y.p ∧ X.q-e ≤ Y.q ∧
  Y.k ≤ X.k+e ∧ Y.h ≤ X.h+e

theorem selection_and_mixed_loss (X Y : SelectionData) (e : Int)
    (h : SelectionPerturbation X Y e) :
    surplus X ≤ surplus Y+3*e ∧ Y.h ≤ X.h+e := by
  unfold SelectionPerturbation at h
  unfold surplus
  constructor <;> omega

def rankPath : CutData → List (CutData × Int) → Prop
  | _, [] => True
  | X, (Y,e)::xs => RankPerturbation X Y e ∧ rankPath Y xs

def endCut : CutData → List (CutData × Int) → CutData
  | X, [] => X
  | _, (Y,_)::xs => endCut Y xs

def rankCost (xs : List (CutData × Int)) : Int := (xs.map Prod.snd).sum

theorem accumulated_defect_loss (X : CutData) (xs : List (CutData × Int))
    (h : rankPath X xs) : defect X ≤ defect (endCut X xs)+3*rankCost xs := by
  induction xs generalizing X with
  | nil => simp [endCut, rankCost]
  | cons pair xs ih =>
    obtain ⟨Y,e⟩ := pair
    have hlocal := defect_loss X Y e h.1
    have hrest := ih Y h.2
    change defect X ≤ defect (endCut Y xs)+3*(e+rankCost xs)
    omega

#print axioms comb_congr
#print axioms comb_zero_coeff
#print axioms comb_neg
#print axioms map_comb
#print axioms split_comb
#print axioms full_span_charge
#print axioms shared_complement_dimension
#print axioms exact_additive_joint_capacity
#print axioms exact_additive_joint_capacity_int
#print axioms joint_capacity_nonpositive
#print axioms defect_loss
#print axioms selection_and_mixed_loss
#print axioms accumulated_defect_loss

end MixedStability
