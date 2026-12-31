import Std

/-! Abstract odd signed-product obstruction. The algebra may have zero divisors:
the conclusion is that the ordered product is fixed by the sign involution.
Nonzero complex products are not fixed. No tensor decomposition is assumed here. -/
namespace Cycle19.SignedProduct

def total {ι M : Type} (op : M → M → M) (e : M) (g : ι → M) : List ι → M
  | [] => e
  | i :: is => op (g i) (total op e g is)

theorem total_perm {ι M : Type} (op : M → M → M) (e : M) (g : ι → M)
    (assoc : ∀ a b c, op a (op b c) = op (op a b) c)
    (comm : ∀ a b, op a b = op b a) {l l' : List ι} (hp : l.Perm l') :
    total op e g l = total op e g l' := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [total, ih]
  | swap a b tail => simp only [total]; rw [assoc, comm (g b) (g a), ← assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem total_pointwise {ι M : Type} (op : M → M → M) (e : M)
    (assoc : ∀ a b c, op a (op b c) = op (op a b) c)
    (comm : ∀ a b, op a b = op b a) (unit : op e e = e)
    (g h : ι → M) (l : List ι) :
    total op e (fun i => op (g i) (h i)) l =
      op (total op e g l) (total op e h l) := by
  induction l with
  | nil => exact unit.symm
  | cons i is ih =>
    simp only [total, ih]
    let u := total op e g is
    let v := total op e h is
    change op (op (g i) (h i)) (op u v) = op (op (g i) u) (op (h i) v)
    rw [← assoc, ← assoc, assoc (h i) u v, comm (h i) u, ← assoc]

def flips {M : Type} (neg : M → M) : Nat → M → M
  | 0, x => x
  | n+1, x => neg (flips neg n x)

theorem odd_flips {M : Type} (neg : M → M) (inv : ∀ x, neg (neg x) = x)
    (k : Nat) (x : M) : flips neg (2*k+1) x = neg x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega]
    change neg (neg (flips neg (2*k+1) x)) = neg x
    rw [inv, ih]

private theorem commute_flips {M : Type} (op : M → M → M) (neg : M → M)
    (right : ∀ a b, op a (neg b) = neg (op a b)) (n : Nat) (a b : M) :
    op a (flips neg n b) = flips neg n (op a b) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [flips, right, ih]

theorem total_negative {ι M : Type} (op : M → M → M) (e : M) (neg : M → M)
    (left : ∀ a b, op (neg a) b = neg (op a b))
    (right : ∀ a b, op a (neg b) = neg (op a b))
    (g : ι → M) (l : List ι) :
    total op e (fun i => neg (g i)) l = flips neg l.length (total op e g l) := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    simp only [total, ih, left, List.length_cons, flips]
    rw [commute_flips op neg right]

private theorem total_map {ι M : Type} (op : M → M → M) (e : M) (g : ι → M)
    (s : ι → ι) (l : List ι) :
    total op e (fun i => g (s i)) l = total op e g (l.map s) := by
  induction l with
  | nil => rfl
  | cons i is ih => simp only [total, List.map_cons, ih]

theorem independent_permutations_sign_fix {ι M : Type}
    (op : M → M → M) (e : M) (neg : M → M)
    (assoc : ∀ a b c, op a (op b c) = op (op a b) c)
    (comm : ∀ a b, op a b = op b a) (unit : op e e = e)
    (inv : ∀ x, neg (neg x) = x)
    (left : ∀ a b, op (neg a) b = neg (op a b))
    (x u : ι → M) (s t : ι → ι) (l : List ι) (k : Nat)
    (odd : l.length=2*k+1) (hs : (l.map s).Perm l) (ht : (l.map t).Perm l)
    (h : ∀ i, op (x i) (u i) = neg (op (x (s i)) (u (t i)))) :
    op (total op e x l) (total op e u l) = neg (op (total op e x l) (total op e u l)) := by
  have right (a b : M) : op a (neg b) = neg (op a b) := by
    rw [comm, left, comm b a]
  have hf : (fun i => op (x i) (u i)) = (fun i => neg (op (x (s i)) (u (t i)))) :=
    funext h
  calc
    _ = total op e (fun i => op (x i) (u i)) l := (total_pointwise op e assoc comm unit x u l).symm
    _ = total op e (fun i => neg (op (x (s i)) (u (t i)))) l := by rw [hf]
    _ = flips neg l.length (total op e (fun i => op (x (s i)) (u (t i))) l) :=
      total_negative op e neg left right _ l
    _ = neg (op (total op e x l) (total op e u l)) := by
      rw [odd, odd_flips neg inv k, total_pointwise op e assoc comm unit
        (fun i => x (s i)) (fun i => u (t i)) l, total_map op e x s l, total_map op e u t l,
        total_perm op e x assoc comm hs, total_perm op e u assoc comm ht]

#print axioms total_perm
#print axioms total_pointwise
#print axioms odd_flips
#print axioms total_negative
#print axioms independent_permutations_sign_fix
end Cycle19.SignedProduct
