import Std
namespace GateCover

def bit (x : Bool) : Nat := if x then 1 else 0
def total {I : Type} (xs : List I) (f : I → Nat) : Nat := (xs.map f).sum

private theorem total_add {I : Type} (xs : List I) (f g : I → Nat) :
    total xs (fun i=>f i+g i)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change f i+g i+total is (fun j=>f j+g j)=f i+total is f+(g i+total is g)
    rw [ih]
    omega

private theorem total_const {I : Type} (xs : List I) (a : Nat) :
    total xs (fun _=>a)=xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons i is ih =>
    change a+total is (fun _=>a)=(is.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul]
    omega

theorem total_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → Nat) :
    total xs (fun i=>total ys (f i))=total ys (fun j=>total xs (fun i=>f i j)) := by
  induction xs with
  | nil =>
    change 0=total ys (fun _=>0)
    rw [total_const,Nat.mul_zero]
  | cons i is ih =>
    change total ys (f i)+total is (fun x=>total ys (f x)) =
      total ys (fun j=>f i j+total is (fun x=>f x j))
    rw [total_add,ih]

private theorem total_ge {I : Type} (xs : List I) (f : I → Nat)
    (h : ∀ i∈xs, 1≤f i) : xs.length≤total xs f := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    change is.length+1≤f i+total is f
    have H := h i (by simp)
    have HH := ih (fun j hj=>h j (by simp [hj]))
    omega

theorem total_saturates {I : Type} (xs : List I) (f : I → Nat)
    (h : ∀ i∈xs, 1≤f i) (he : total xs f=xs.length) :
    ∀ i∈xs, f i=1 := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    have htail : ∀ j∈is, 1≤f j := fun j hj=>h j (by simp [hj])
    have HG := total_ge is f htail
    have Hi := h i (by simp)
    change f i+total is f=is.length+1 at he
    intro j hj
    rcases List.mem_cons.mp hj with hji | ht
    · subst j
      omega
    · exact ih htail (by omega) j ht

/-- Count hits in a slot by actual Boolean flags across all labels. -/
def hits {q k : Nat} (flag : Fin q → Fin k → Bool) (j : Fin k) : Nat :=
  total (List.finRange q) (fun h=>bit (flag h j))

/-- Double count the actual incidence flags. -/
theorem hit_total {q k : Nat} (flag : Fin q → Fin k → Bool) (a : Nat)
    (ha : ∀ h, total (List.finRange k) (fun j=>bit (flag h j))=a) :
    total (List.finRange k) (hits flag)=q*a := by
  unfold hits
  rw [total_swap]
  have he : (fun h => total (List.finRange k) (fun j=>bit (flag h j))) =
      (fun _ : Fin q=>a) := funext ha
  rw [he,total_const,List.length_finRange]

/-- If every low-incidence slot requires rank at least q minus its
incidence count, and the available rank is at most b=q-1, each slot
has at least one hit. The exact total incidence budget then forces
one hit and exactly rank b at every slot. -/
theorem cover_saturation (a b : Nat)
    (flag : Fin (b+1) → Fin ((b+1)*a) → Bool)
    (R : Fin ((b+1)*a) → Nat)
    (ha : ∀ h, total (List.finRange ((b+1)*a)) (fun j=>bit (flag h j))=a)
    (hr : ∀ j, R j≤b)
    (hlow : ∀ j, hits flag j≤1 → b+1-hits flag j≤R j) :
    ∀ j, hits flag j=1 ∧ R j=b := by
  have hpos : ∀ j, 1≤hits flag j := by
    intro j
    by_cases hz : hits flag j=0
    · have H := hlow j (by omega)
      have HH := hr j
      omega
    · omega
  have he := hit_total flag a ha
  have he' : total (List.finRange ((b+1)*a)) (hits flag)=
      (List.finRange ((b+1)*a)).length := by
    simpa using he
  have hsat := total_saturates (List.finRange ((b+1)*a)) (hits flag)
    (fun j _=>hpos j) he'
  intro j
  have H := hsat j (List.mem_finRange j)
  have HH := hlow j (by omega)
  have HR := hr j
  exact ⟨H,by omega⟩

#print axioms GateCover.total_swap
#print axioms GateCover.total_saturates
#print axioms GateCover.hit_total
#print axioms GateCover.cover_saturation
end GateCover
