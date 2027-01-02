import Std

/- Nilpotent reduction and determinant arithmetic for the injective
   odd-to-even arrow when the reduction of the actual odd kernel
   is zero. The algebraic lift laws, Smith bases and determinant
   identities are supplied explicitly; not a cohomology library. -/
namespace Rigid

variable {V U : Type}

def iter (n : V → V) : Nat → V → V
  | 0, x => x
  | k+1, x => n (iter n k x)

theorem nilpotentTrap {n : V → V} {z : V} {S : V → Prop}
    (stable : ∀ x, S x → S (n x))
    (kernel : ∀ x, S x → n x = z → x = z)
    (x : V) (k : Nat) (hx : S x) (dead : iter n k x = z) : x = z := by
  induction k with
  | zero => exact dead
  | succ k ih =>
    have hs : ∀ i, S (iter n i x) := by
      intro i
      induction i with
      | zero => exact hx
      | succ i h => exact stable _ h
    exact ih (kernel _ (hs k) dead)

structure Lift (U V : Type) (r s : Nat) where
  D : U → U
  X : U → U
  K : U → U
  t : U → U
  red : U → V
  n : V → V
  K0 : V → V
  zero : V
  oddKernel : V → Prop
  evenKernel : V → Prop
  filtered : Nat → U → Prop
  comm : ∀ u, X (D u) = D (X u)
  power : ∀ u, D (X u) = iter t s (K u)
  redD : ∀ u, red (D u) = n (red u)
  redK : ∀ u, red (K u) = K0 (red u)
  stable : ∀ u i, filtered i u → filtered i (D u)
  cancel : ∀ u, filtered (s+1) (iter t s u) → filtered 1 u
  redZero : ∀ u, filtered 1 u → red u = zero
  descend : ∀ u, filtered (s+1) u → filtered s u
  even : ∀ u, filtered s (X u) → evenKernel (red u)
  nilp : ∀ x, iter n r x = zero
  inject : ∀ x, n x = zero → K0 x = zero → evenKernel x → oddKernel x
  noOdd : ∀ x, oddKernel x → x = zero

variable {r s : Nat}

def primitive (L : Lift U V r s) (x : V) : Prop :=
  ∃ u : U, L.red u = x ∧ L.filtered (s+1) (L.X u)

theorem primitiveStable (L : Lift U V r s) {x : V}
    (hx : primitive L x) : primitive L (L.n x) := by
  obtain ⟨u,e,h⟩ := hx
  refine ⟨L.D u, ?_, ?_⟩
  · rw [L.redD, e]
  · rw [L.comm]
    exact L.stable _ _ h

theorem primitiveKilled (L : Lift U V r s) {x : V}
    (hx : primitive L x) : L.K0 x = L.zero := by
  obtain ⟨u,e,h⟩ := hx
  have hh := L.stable _ _ h
  rw [L.power] at hh
  have hz := L.redZero _ (L.cancel _ hh)
  rw [L.redK, e] at hz
  exact hz

theorem primitiveEven (L : Lift U V r s) {x : V}
    (hx : primitive L x) : L.evenKernel x := by
  obtain ⟨u,e,h⟩ := hx
  rw [← e]
  exact L.even _ (L.descend _ h)

theorem primitiveZero (L : Lift U V r s) {x : V}
    (hx : primitive L x) : x = L.zero :=
  nilpotentTrap (fun _ h => primitiveStable L h)
    (fun x h hn => L.noOdd x (L.inject x hn (primitiveKilled L h)
      (primitiveEven L h))) x r hx (L.nilp x)

/- Finite or infinite elementary divisors: a bad exponent comes
   with a primitive lift, including at a zero Smith entry. -/
theorem noBadSmith (L : Lift U V r s) {e : List (Option Nat)}
    (witness : ∀ a ∈ e, (a = none ∨ ∃ d, a = some d ∧ s < d) →
      ∃ x, primitive L x ∧ x ≠ L.zero) :
    ∀ a ∈ e, ∃ d, a = some d ∧ d ≤ s := by
  intro a ha
  cases a with
  | none =>
    obtain ⟨x,h,hn⟩ := witness none ha (Or.inl rfl)
    exact (hn (primitiveZero L h)).elim
  | some d =>
    by_cases h : d ≤ s
    · exact ⟨d,rfl,h⟩
    · obtain ⟨x,hx,hn⟩ := witness (some d) ha (Or.inr ⟨d,rfl,by omega⟩)
      exact (hn (primitiveZero L hx)).elim

def live (s : Nat) (xs : List Nat) : Nat :=
  (xs.filter (fun a => a < s)).length

theorem smithSum {s : Nat} {xs : List Nat}
    (cap : ∀ a ∈ xs, a ≤ s) :
    xs.sum + live s xs ≤ s*xs.length := by
  induction xs with
  | nil => simp [live]
  | cons a xs ih =>
    have h := cap a (List.mem_cons_self ..)
    have hh := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx))
    simp only [live, List.filter_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    by_cases b : a < s <;> simp [b] <;> omega

theorem linearPrice {r q f g d : Nat} {xs : List Nat}
    (hq : 1 ≤ q) (hr : 1 ≤ r) (rank : g ≤ f)
    (len : xs.length = f)
    (cap : ∀ a ∈ xs, a ≤ q*r)
    (forward : g ≤ live (q*r) xs)
    (det : xs.sum = (r-1)*d)
    (nonunit : q*f+1 ≤ d) :
    r-1 ≤ (q-1)*g + q*(f-g) := by
  have h := smithSum cap
  rw [len, det] at h
  have b := Nat.mul_le_mul_left (r-1) nonunit
  rw [Nat.mul_add, Nat.mul_one] at b
  have e : q*r*f = (r-1)*(q*f) + q*f := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, show r-1+1 = r by omega]
    ac_rfl
  rw [e] at h
  have a : q*f = q*g + q*(f-g) := by rw [← Nat.mul_add, show g + (f-g) = f by omega]
  have c : q*g = (q-1)*g+g := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, show q-1+1=q by omega]
  rw [c] at a
  omega

end Rigid
#print axioms Rigid.iter
#print axioms Rigid.nilpotentTrap
#print axioms Rigid.primitive
#print axioms Rigid.primitiveStable
#print axioms Rigid.primitiveKilled
#print axioms Rigid.primitiveEven
#print axioms Rigid.primitiveZero
#print axioms Rigid.noBadSmith
#print axioms Rigid.live
#print axioms Rigid.smithSum
#print axioms Rigid.linearPrice
