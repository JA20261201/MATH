import Std
namespace Concentration

def total {m : Nat} (c : Fin m → Nat) : Nat := ((List.finRange m).map c).sum

private theorem one_le_sum {I : Type} (xs : List I) (c : I → Nat) (i : I)
    (hi : i∈xs) : c i≤(xs.map c).sum := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with he | ht
    · subst x
      omega
    · have H := ih ht
      omega

theorem two_le_sum {I : Type} (xs : List I) (c : I → Nat) (i j : I)
    (hi : i∈xs) (hj : j∈xs) (hne : i≠j) : c i+c j≤(xs.map c).sum := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with he | ht
    · subst x
      have hj' := (List.mem_cons.mp hj).resolve_left (Ne.symm hne)
      have H := one_le_sum xs c j hj'
      omega
    · rcases List.mem_cons.mp hj with he | hu
      · subst x
        have H := one_le_sum xs c i ht
        omega
      · have H := ih ht hu
        omega

/-- Actual path connectivity, with one admitted change at every step. -/
inductive Reach {S : Type} (edge : S → S → Prop) : S → S → Prop
  | refl (s : S) : Reach edge s s
  | step {x y z : S} : Reach edge x y → edge y z → Reach edge x z

/-- Adjacent selections cannot have different large components. -/
theorem adjacent_large {S : Type} {m a : Nat} (ha : 0<a)
    (count : S → Fin m → Nat) (edge : S → S → Prop)
    (cap : ∀ x, total (count x)≤2*a-2)
    (change : ∀ x y, edge x y → ∀ i, count x i≤count y i+1 ∧ count y i≤count x i+1)
    {x y : S} (hxy : edge x y) {i j : Fin m}
    (hi : a≤count x i) (hj : a≤count y j) : i=j := by
  apply Classical.byContradiction
  intro hne
  have H := two_le_sum (List.finRange m) (count x) i j
    (List.mem_finRange i) (List.mem_finRange j) hne
  have Hcap := cap x
  have Hnear := (change x y hxy j).2
  unfold total at Hcap
  omega

/-- The initial large component persists along every path. -/
theorem path_large {S : Type} {m a : Nat}
    (count : S → Fin m → Nat) (edge : S → S → Prop)
    (cap : ∀ x, total (count x)≤2*a-2)
    (large : ∀ x, ∃ i, a≤count x i)
    (change : ∀ x y, edge x y → ∀ i, count x i≤count y i+1 ∧ count y i≤count x i+1)
    {x y : S} (hxy : Reach edge x y) {i : Fin m} (hi : a≤count x i) :
    a≤count y i := by
  by_cases ha : a=0
  · simp [ha]
  · induction hxy with
    | refl => exact hi
    | @step y z hxy hyz ih =>
      obtain ⟨j,hj⟩ := large z
      have he := adjacent_large (by omega : 0<a) count edge cap change hyz ih hj
      simpa [he] using hj

/-- A nonempty connected selection graph has one uniformly large component. -/
theorem fixed_large {S : Type} {m a : Nat} (base : S)
    (count : S → Fin m → Nat) (edge : S → S → Prop)
    (connected : ∀ y, Reach edge base y)
    (cap : ∀ x, total (count x)≤2*a-2)
    (large : ∀ x, ∃ i, a≤count x i)
    (change : ∀ x y, edge x y → ∀ i, count x i≤count y i+1 ∧ count y i≤count x i+1) :
    ∃ i, ∀ x, a≤count x i := by
  obtain ⟨i,hi⟩ := large base
  exact ⟨i,fun x => path_large count edge cap large change (connected x) hi⟩

/-- Each compulsory count may be achieved by a different selection.
The common large component nevertheless has compulsory count at least a. -/
theorem compulsory_large {S : Type} {m a : Nat} (base : S)
    (count : S → Fin m → Nat) (edge : S → S → Prop)
    (connected : ∀ y, Reach edge base y)
    (cap : ∀ x, total (count x)≤2*a-2)
    (large : ∀ x, ∃ i, a≤count x i)
    (change : ∀ x y, edge x y → ∀ i, count x i≤count y i+1 ∧ count y i≤count x i+1)
    (compulsory : Fin m → Nat)
    (achieved : ∀ i, ∃ x, count x i=compulsory i) :
    ∃ i, a≤compulsory i := by
  obtain ⟨i,hi⟩ := fixed_large base count edge connected cap large change
  obtain ⟨x,hx⟩ := achieved i
  exact ⟨i,hx ▸ hi x⟩

#print axioms Concentration.two_le_sum
#print axioms Concentration.adjacent_large
#print axioms Concentration.path_large
#print axioms Concentration.fixed_large
#print axioms Concentration.compulsory_large
end Concentration
