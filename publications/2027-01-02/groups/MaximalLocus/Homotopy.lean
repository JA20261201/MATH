import Std

/-!
Removing an augmentation-ideal error on homology.
The derivative rule, commutation and the expression of the error as a
finite sum are inputs. The proof neither constructs a polynomial ring
nor assumes that differentiation descends through quotients.
-/
namespace Reduction

variable {X Y I : Type} [Zero X] [Add X]

def total (a : I → X) (is : List I) : X :=
  is.foldr (fun i z => a i + z) 0

theorem total_map (D : X → X) (zero : D 0 = 0)
    (lin : ∀ x y, D (x+y) = D x + D y)
    (a b : I → X) (h : ∀ i, D (a i) = b i) (is : List I) :
    D (total a is) = total b is := by
  unfold total
  induction is with
  | nil => exact zero
  | cons i is ih => rw [List.foldr_cons, List.foldr_cons, lin, h, ih]

theorem contraction (D : X → X) (zero : D 0 = 0)
    (lin : ∀ x y, D (x+y) = D x + D y)
    (left : ∀ x : X, 0 + x = x)
    (c T diff : I → X → X)
    (comm : ∀ i x, D (c i x) = c i (D x))
    (vanish : ∀ i, diff i 0 = 0)
    (rule : ∀ i x, D (diff i x) = diff i (D x) + T i x)
    (is : List I) (x : X) (cycle : D x = 0) :
    D (total (fun i => c i (diff i x)) is) =
      total (fun i => c i (T i x)) is := by
  apply total_map D zero lin
  intro i
  rw [comm, rule, cycle, vanish, left]

/-- P is any partial quotient chain map, f is scalar multiplication by
x_i - a_i, q is the operator x_i - b_i on the quotient. The discrepancy
is expressed by the given sum upstairs. -/
theorem reduce [Add Y]
    (D : X → X) (zero : D 0 = 0) (lin : ∀ x y, D (x+y) = D x + D y)
    (left : ∀ x : X, 0 + x = x)
    (c T diff : I → X → X)
    (comm : ∀ i x, D (c i x) = c i (D x))
    (vanish : ∀ i, diff i 0 = 0)
    (rule : ∀ i x, D (diff i x) = diff i (D x) + T i x)
    (is : List I) (P : X → Y) (E : Y → Y) (f : X → X) (q : Y → Y)
    (chain : ∀ x, E (P x) = P (D x))
    (error : ∀ x, P (f x) = q (P x) + P (total (fun i => c i (T i x)) is))
    (x : X) (cycle : D x = 0) :
    ∃ u, P (f x) = q (P x) + E u := by
  refine ⟨P (total (fun i => c i (diff i x)) is), ?_⟩
  rw [chain, contraction D zero lin left c T diff comm vanish rule is x cycle, error]

end Reduction
#print axioms Reduction.total
#print axioms Reduction.total_map
#print axioms Reduction.contraction
#print axioms Reduction.reduce
