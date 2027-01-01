import Std
namespace JetBudget

/-- Actual ordered weight of a term, with multiplicities. -/
def degree {I : Type} (w : I → Nat) (xs : List I) : Nat := (xs.map w).sum

/-- Number of positive-degree selections in the given list. -/
def positive {I : Type} (w : I → Nat) (xs : List I) : Nat :=
  (xs.filter (fun i=>decide (0<w i))).length

theorem degree_append {I : Type} (w : I → Nat) (xs ys : List I) :
    degree w (xs++ys)=degree w xs+degree w ys := by
  simp [degree,List.sum_append]

theorem degree_perm {I : Type} (w : I → Nat) {xs ys : List I}
    (h : xs.Perm ys) : degree w xs=degree w ys :=
  (h.map w).sum_nat

theorem degree_ge_positive {I : Type} (w : I → Nat) (xs : List I) :
    positive w xs≤degree w xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    by_cases h : 0<w i
    · simp [positive,degree,h] at ih ⊢
      omega
    · simp [positive,degree,h] at ih ⊢
      omega

theorem fixed_degree {I : Type} (w : I → Nat) (fixed : List I)
    (hf : ∀ i∈fixed, 0<w i) : fixed.length≤degree w fixed := by
  induction fixed with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    have hi := hf i (by simp)
    have hh := ih (fun j hj=>hf j (by simp [hj]))
    change is.length+1≤w i+degree w is
    omega

theorem member_degree {I : Type} (w : I → Nat) (xs : List I) (i : I)
    (hi : i∈xs) : w i≤degree w xs := by
  induction xs with
  | nil => simp at hi
  | cons j js ih =>
    change w i≤w j+degree w js
    rcases List.mem_cons.mp hi with he | ht
    · rw [he]
      omega
    · have H := ih ht
      omega

/-- The fixed radical factors and two positive prot factors overflow
the r-degree truncation. The factor lists partition the actual term by a
permutation, so every counted slot contributes to its degree. -/
theorem protected_overflow {I : Type} (w : I → Nat) (r : Nat)
    (term fixed prot free : List I)
    (hp : term.Perm (fixed++prot++free))
    (hf : ∀ i∈fixed, 0<w i) (hlen : fixed.length+1=r)
    (htwo : 2≤positive w prot) :
    r+1≤degree w term := by
  rw [degree_perm w hp,degree_append,degree_append]
  have H := fixed_degree w fixed hf
  have HH := degree_ge_positive w prot
  omega

/-- A surviving term with r-1 fixed radical factors has at most one degree
left in the union of the prot and free slots. This is stronger than
the requested bound on two free slots or prot first-order changes. -/
theorem first_order {I : Type} (w : I → Nat) (r : Nat)
    (term fixed prot free : List I)
    (hp : term.Perm (fixed++prot++free))
    (hf : ∀ i∈fixed, 0<w i) (hlen : fixed.length+1=r)
    (hs : degree w term≤r) :
    degree w prot+degree w free≤1 ∧ positive w prot≤1 := by
  rw [degree_perm w hp,degree_append,degree_append] at hs
  have H := fixed_degree w fixed hf
  have HH := degree_ge_positive w prot
  omega

/-- With r fixed radical factors, all remaining slots must have degree zero. -/
theorem all_scalar {I : Type} (w : I → Nat) (r : Nat)
    (term fixed prot free : List I)
    (hp : term.Perm (fixed++prot++free))
    (hf : ∀ i∈fixed, 0<w i) (hlen : fixed.length=r)
    (hs : degree w term≤r) :
    (∀ i∈prot, w i=0) ∧ (∀ i∈free, w i=0) := by
  rw [degree_perm w hp,degree_append,degree_append] at hs
  have H := fixed_degree w fixed hf
  constructor
  · intro i hi
    have HH := member_degree w prot i hi
    omega
  · intro i hi
    have HH := member_degree w free i hi
    omega

/-- Owner first-order reading: when r-1 other radical selections are fixed,
any varying slot among the remaining slots has degree at most one. -/
theorem varying_degree {I : Type} (w : I → Nat) (r : Nat)
    (term fixed prot free : List I)
    (hp : term.Perm (fixed++prot++free))
    (hf : ∀ i∈fixed, 0<w i) (hlen : fixed.length+1=r)
    (hs : degree w term≤r) (i : I) (hi : i∈prot++free) :
    w i≤1 := by
  have H := (first_order w r term fixed prot free hp hf hlen hs).1
  have HH := member_degree w (prot++free) i hi
  rw [degree_append] at HH
  omega

#print axioms JetBudget.degree_append
#print axioms JetBudget.degree_perm
#print axioms JetBudget.degree_ge_positive
#print axioms JetBudget.fixed_degree
#print axioms JetBudget.member_degree
#print axioms JetBudget.protected_overflow
#print axioms JetBudget.first_order
#print axioms JetBudget.all_scalar
#print axioms JetBudget.varying_degree
end JetBudget
