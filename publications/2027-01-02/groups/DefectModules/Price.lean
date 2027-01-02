import Std

/- prop:price. Elementary leading coefficient and independent union argument.
   The row maps below are finite linear combinations of the retained vectors.
   Independence of the retained terminal rows and of the surviving even rows
   modulo W' + C is supplied by the two path-filtration arguments. -/
namespace Cycle330.Price

structure Space (M : Type) where
  zero : M
  add : M -> M -> M
  zeroAdd : forall x, add zero x = x
  addZero : forall x, add x zero = x
  assoc : forall x y z, add (add x y) z = add x (add y z)
  cancel : forall x y, add x y = zero -> y = zero -> x = zero
  N : M -> M
  Nz : N zero = zero
  Na : forall x y, N (add x y) = add (N x) (N y)

variable {M : Type} (S : Space M)

def power : Nat -> M -> M
  | 0, x => x
  | n+1, x => S.N (power n x)

theorem powerZero (n : Nat) : power S n S.zero = S.zero := by
  induction n with
  | zero => rfl
  | succ i ih => rw [power, ih, S.Nz]

theorem powerAdd (n : Nat) (x y : M) :
    power S n (S.add x y) = S.add (power S n x) (power S n y) := by
  induction n with
  | zero => rfl
  | succ i ih => rw [power, ih, S.Na, power, power]

theorem commute (n : Nat) (x : M) : power S n (S.N x) = power S (n+1) x := by
  induction n with
  | zero => rfl
  | succ i ih => exact congrArg S.N ih

theorem compose (a b : Nat) (x : M) :
    power S a (power S b x) = power S (a+b) x := by
  induction a with
  | zero => simp [power]
  | succ i ih =>
    rw [power, ih, show i+1+b = (i+b)+1 by omega, power]

theorem highZero (a b : Nat) {x : M} (h : a ≤ b)
    (g : power S a x = S.zero) : power S b x = S.zero := by
  rw [show b = (b-a)+a by omega, ← compose, g, powerZero]

def horner : Nat -> (Nat -> M) -> M
  | 0, _ => S.zero
  | n+1, f => S.add (f 0) (S.N (horner n (fun i => f (i+1))))

theorem hornerZero (n d : Nat) (f : Nat -> M)
    (nil : ∀ i, power S d (f i) = S.zero) : power S d (horner S n f) = S.zero := by
  induction n generalizing f d with
  | zero => exact powerZero S d
  | succ n ih =>
    rw [horner, powerAdd, nil, S.zeroAdd, commute, power, ih d _ (fun i => nil (i+1)), S.Nz]

/- This is precisely extraction of the first nonzero layer by applying
   the complementary N power. All higher layers vanish by nilpotence. -/
theorem leading (n d : Nat) (f : Nat -> M)
    (nil : ∀ i, power S (d+1) (f i) = S.zero) :
    power S d (horner S (n+1) f) = power S d (f 0) := by
  rw [horner, powerAdd, commute, hornerZero S n (d+1) _ (fun i => nil (i+1)), S.addZero]

variable {C : Type} (cz : C) (row : C -> M)

theorem independentLayers (d n a : Nat) (c : Nat -> C)
    (len : a+n = d+1)
    (rowzero : row cz = S.zero)
    (nil : ∀ u, power S (d+1) (row u) = S.zero)
    (terminal : ∀ u, power S d (row u) = S.zero -> u = cz)
    (eq : power S a (horner S n (fun i => row (c i))) = S.zero) :
    ∀ i, i < n -> c i = cz := by
  induction n generalizing a c with
  | zero => intro i hi; omega
  | succ k ih =>
    have ha : a ≤ d := by omega
    have hz := congrArg (power S (d-a)) eq
    rw [compose, show d-a+a=d by omega, powerZero, leading S k d _ (fun i => nil (c i))] at hz
    have h0 := terminal (c 0) hz
    rw [horner, h0, rowzero, S.zeroAdd, commute] at eq
    have ht := ih (a+1) (fun i => c (i+1)) (by omega) eq
    intro i hi
    cases i with
    | zero => exact h0
    | succ j => exact ht j (by omega)

/- For d=r-2, the layers counted inside NK have exponents 1 through d.
   Here the coefficients c are entire finite coefficient rows. -/
theorem layers (d : Nat) (c : Nat -> C)
    (rowzero : row cz = S.zero)
    (nil : ∀ u, power S (d+1) (row u) = S.zero)
    (terminal : ∀ u, power S d (row u) = S.zero -> u = cz)
    (eq : S.N (horner S d (fun i => row (c i))) = S.zero) :
    ∀ i, i < d -> c i = cz :=
  independentLayers S cz row d d 1 c (by omega) rowzero nil terminal eq

/-
  H represents W'+C (which contains NK and the selected last even entries).
  End represents the combinations of those last entries; Head represents
  combinations of the other retained even entries. Terminal injectivity
  implies End is independent modulo NK, since L vanishes on NK.
  We prove independence for their union with the N-power layers.
-/
theorem independentUnion {A B : Type} (az : A) (bz : B)
    (head : A -> M) (last : B -> M) (H : M -> Prop)
    (d : Nat)
    (hz : head az = S.zero) (lz : last bz = S.zero)
    (Hlast : ∀ b, H (last b))
    (Hadd : ∀ x y, H x -> H y -> H (S.add x y))
    (HN : ∀ x, power S (d+1) x = S.zero -> H (S.N x))
    (opp : ∀ x y, S.add x y = S.zero -> H y -> H x)
    (headind : ∀ a, H (head a) -> a = az)
    (lastind : ∀ b, power S d (last b) = S.zero -> b = bz)
    (rowzero : row cz = S.zero)
    (nil : ∀ u, power S (d+1) (row u) = S.zero)
    (terminal : ∀ u, power S d (row u) = S.zero -> u = cz)
    (a : A) (b : B) (c : Nat -> C)
    (eq : S.add (head a) (S.add (last b) (S.N (horner S d (fun i => row (c i))))) = S.zero) :
    a = az ∧ b = bz ∧ ∀ i, i < d -> c i = cz := by
  have hnil := hornerZero S d (d+1) (fun i => row (c i)) (fun i => nil (c i))
  have ha := headind a (opp _ _ eq (Hadd _ _ (Hlast b) (HN _ hnil)))
  rw [ha, hz, S.zeroAdd] at eq
  have q := congrArg (power S d) eq
  rw [powerAdd, commute, hnil, S.addZero, powerZero] at q
  have hb := lastind b q
  rw [hb, lz, S.zeroAdd] at eq
  exact ⟨ha, hb, layers S cz row d c rowzero nil terminal eq⟩

/- Finite combinations really are rows. The weighted vector terms come
   from scalar multiplication by coefficients in K. No independence of
   N-power layers or of the union is an input to rowConditions. -/
def combination {I K : Type} (sm : K -> M -> M) (v : I -> M) (c : I -> K) :
    List I -> M
  | [] => S.zero
  | i :: is => S.add (sm (c i) (v i)) (combination sm v c is)

theorem combinationPower {I K : Type} (sm : K -> M -> M)
    (comm : ∀ a x, S.N (sm a x) = sm a (S.N x))
    (v : I -> M) (c : I -> K) (n : Nat) (is : List I) :
    power S n (combination S sm v c is) =
      combination S sm (fun i => power S n (v i)) c is := by
  have pc : ∀ a x, power S n (sm a x) = sm a (power S n x) := by
    induction n with
    | zero => intro a x; rfl
    | succ n ih => intro a x; rw [power, ih, comm, power]
  induction is with
  | nil => exact powerZero S n
  | cons i is ih => rw [combination, powerAdd, pc, ih, combination]

theorem combinationZero {I K : Type} (sm : K -> M -> M) (v : I -> M)
    (c : I -> K) (is : List I)
    (h : ∀ i ∈ is, sm (c i) (v i) = S.zero) :
    combination S sm v c is = S.zero := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [combination, h i (by simp), ih (fun j hj => h j (by simp [hj])), S.zeroAdd]

theorem rowConditions {I K : Type} (sm : K -> M -> M) (kzero : K)
    (comm : ∀ a x, S.N (sm a x) = sm a (S.N x))
    (sm0 : ∀ x, sm kzero x = S.zero) (smz : ∀ a, sm a S.zero = S.zero)
    (d : Nat) (v : I -> M) (is : List I)
    (nil : ∀ i ∈ is, power S (d+1) (v i) = S.zero)
    (ind : ∀ c : I -> K,
      combination S sm (fun i => power S d (v i)) c is = S.zero ->
        c = (fun _ => kzero)) :
    let r := fun c : I -> K => combination S sm v c is
    (r (fun _ => kzero) = S.zero) ∧
    (∀ c, power S (d+1) (r c) = S.zero) ∧
    (∀ c, power S d (r c) = S.zero -> c = (fun _ => kzero)) := by
  dsimp only
  refine ⟨combinationZero S sm v _ is (fun i _ => sm0 (v i)), ?_, ?_⟩
  · intro c
    rw [combinationPower S sm comm]
    exact combinationZero S sm _ c is (fun i hi => by rw [nil i hi, smz])
  · intro c h
    rw [combinationPower S sm comm] at h
    exact ind c h

end Cycle330.Price
#print axioms Cycle330.Price.power
#print axioms Cycle330.Price.powerZero
#print axioms Cycle330.Price.powerAdd
#print axioms Cycle330.Price.commute
#print axioms Cycle330.Price.compose
#print axioms Cycle330.Price.highZero
#print axioms Cycle330.Price.horner
#print axioms Cycle330.Price.hornerZero
#print axioms Cycle330.Price.leading
#print axioms Cycle330.Price.independentLayers
#print axioms Cycle330.Price.layers
#print axioms Cycle330.Price.independentUnion
#print axioms Cycle330.Price.combination
#print axioms Cycle330.Price.combinationPower
#print axioms Cycle330.Price.combinationZero
#print axioms Cycle330.Price.rowConditions
