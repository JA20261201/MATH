import Std

/- Rational approximation by a common denominator. Each retained piece
   supplies a bounded rational approximation; a discarded piece costs
   exactly its full rank. -/
namespace Aggregate

variable {A : Type} (m h d b : A → Nat) (T L tau0 q : Nat)

def total (f : A → Nat) (xs : List A) : Nat := (xs.map f).sum

theorem piece {M H D B k gap : Nat}
    (pos : 0 < D) (mul : L = D*k)
    (lo : D*M ≤ B*T + 2*H) (hi : B*T ≤ D*M + 2*H)
    (lowgap : tau0 ≤ gap) (budget : D*gap ≤ 2*H*(q+2)*T) :
    ∃ P, L*M ≤ P*T + L*(2*H) ∧ P*T ≤ L*M + L*(2*H) ∧
      D*tau0 ≤ 2*H*(q+2)*T := by
  refine ⟨B*k, ?_, ?_, ?_⟩
  · have a := Nat.mul_le_mul_right k lo
    rw [Nat.add_mul] at a
    rw [mul]
    rw [Nat.mul_right_comm D k M, Nat.mul_right_comm B k T, Nat.mul_right_comm D k (2*H)]
    rw [Nat.mul_assoc D (2*H) k, Nat.mul_left_comm D (2*H) k]
    have p' : 2*H*k ≤ 2*H*(D*k) := by
      have v := Nat.mul_le_mul_right k (show 1 ≤ D by omega)
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (2*H) v
    have p'' : 2*H*k ≤ 2*H*(k*D) := by simpa [Nat.mul_comm k D] using p'
    omega
  · have a := Nat.mul_le_mul_right k hi
    have p' : 2*H*k ≤ D*(2*H)*k := by
      have v := Nat.mul_le_mul_left (2*H) (show 1 ≤ D by omega)
      rw [Nat.mul_comm (2*H) D, Nat.mul_one] at v
      exact Nat.mul_le_mul_right k v
    rw [Nat.add_mul] at a
    rw [mul, Nat.mul_right_comm D k M, Nat.mul_right_comm B k T, Nat.mul_right_comm D k (2*H)]
    omega
  · exact Nat.le_trans (Nat.mul_le_mul_left D lowgap) budget

theorem omitted {M H D : Nat} (hm : H = M) (hd : D = 0) :
    ∃ P, L*M ≤ P*T + L*(2*H) ∧ P*T ≤ L*M + L*(2*H) ∧
      D*tau0 ≤ 2*H*(q+2)*T := by
  refine ⟨0, ?_, by simp, by simp [hd]⟩
  have a := Nat.mul_le_mul_left L (show M ≤ 2*H by omega)
  simpa using a

theorem combine (xs : List A)
    (localInput : ∀ x ∈ xs,
      ∃ P, L*m x ≤ P*T + L*(2*h x) ∧ P*T ≤ L*m x + L*(2*h x) ∧
        d x*tau0 ≤ 2*h x*(q+2)*T) :
    ∃ P, L*total m xs ≤ P*T + L*(2*total h xs) ∧
      P*T ≤ L*total m xs + L*(2*total h xs) ∧
      total d xs*tau0 ≤ 2*total h xs*(q+2)*T := by
  induction xs with
  | nil => exact ⟨0, by simp [total], by simp [total], by simp [total]⟩
  | cons x xs ih =>
    obtain ⟨p,a,c,e⟩ := localInput x (by simp)
    obtain ⟨P,b,f,g⟩ := ih (fun y hy => localInput y (by simp [hy]))
    refine ⟨p+P, ?_, ?_, ?_⟩
    · simp only [total, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul] at *; omega
    · simp only [total, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul] at *; omega
    · simp only [total, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul] at *; omega

theorem core (xs : List A) (G H w : Nat)
    (input : ∀ x ∈ xs, (h x = m x ∧ d x = 0) ∨
      (0 < d x ∧ d x ∣ L ∧
        d x*m x ≤ b x*T + 2*h x ∧ b x*T ≤ d x*m x + 2*h x ∧
        ∃ gap, tau0 ≤ gap ∧ T = (q-1)*m x+gap ∧ d x*gap ≤ 2*h x*(q+2)*T))
    (ranks : total m xs+w = G+H) (deficits : total h xs ≤ H) :
    ∃ P, G*L ≤ P*T + L*(3*H+w) ∧ P*T ≤ G*L + L*(3*H+w) ∧
      total d xs*tau0 ≤ 2*H*(q+2)*T := by
  have localInput : ∀ x ∈ xs,
      ∃ P, L*m x ≤ P*T + L*(2*h x) ∧ P*T ≤ L*m x + L*(2*h x) ∧
        d x*tau0 ≤ 2*h x*(q+2)*T := by
    intro x hx
    rcases input x hx with ⟨a,c⟩|⟨p,⟨k,hk⟩,a,c,gap,lg,_,bk⟩
    · exact omitted T L tau0 q a c
    · exact piece T L tau0 q p hk a c lg bk
  obtain ⟨P,a,c,e⟩ := combine m h d T L tau0 q xs localInput
  have rankL := congrArg (L*·) ranks
  have loss := Nat.mul_le_mul_left L (Nat.mul_le_mul_left 2 deficits)
  have den := Nat.mul_le_mul_right T (Nat.mul_le_mul_right (q+2) (Nat.mul_le_mul_left 2 deficits))
  refine ⟨P, ?_, ?_, by omega⟩
  · simp only [Nat.mul_add, Nat.mul_comm G L] at rankL ⊢
    rw [show L*(3*H) = L*(2*H)+L*H by rw [←Nat.mul_add]; congr 1; omega]
    omega
  · simp only [Nat.mul_add, Nat.mul_comm G L] at rankL ⊢
    rw [show L*(3*H) = L*(2*H)+L*H by rw [←Nat.mul_add]; congr 1; omega]
    omega

theorem commonMultiple (xs : List A) :
    ∃ D, 0 < D ∧ ∀ x ∈ xs, d x ≠ 0 → d x ∣ D := by
  induction xs with
  | nil => exact ⟨1, by omega, by simp⟩
  | cons x xs ih =>
    obtain ⟨D, pos, prop⟩ := ih
    by_cases dx : d x = 0
    · refine ⟨D, pos, ?_⟩
      intro y hy nz
      rcases List.mem_cons.mp hy with rfl|hy
      · exact False.elim (nz dx)
      · exact prop y hy nz
    · refine ⟨d x*D, Nat.mul_pos (by omega) pos, ?_⟩
      intro y hy nz
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨D, rfl⟩
      · obtain ⟨k, hk⟩ := prop y hy nz
        exact ⟨d x*k, by rw [hk, Nat.mul_left_comm]⟩

theorem coreExists (xs : List A) (G H w : Nat)
    (input : ∀ x ∈ xs, (h x = m x ∧ d x = 0) ∨
      (0 < d x ∧
        d x*m x ≤ b x*T + 2*h x ∧ b x*T ≤ d x*m x + 2*h x ∧
        ∃ gap, tau0 ≤ gap ∧ T = (q-1)*m x+gap ∧ d x*gap ≤ 2*h x*(q+2)*T))
    (ranks : total m xs+w = G+H) (deficits : total h xs ≤ H) :
    ∃ D P, 0 < D ∧ G*D ≤ P*T + D*(3*H+w) ∧ P*T ≤ G*D + D*(3*H+w) ∧
      total d xs*tau0 ≤ 2*H*(q+2)*T := by
  obtain ⟨D,pos,prop⟩ := commonMultiple d xs
  have inp : ∀ x ∈ xs, (h x = m x ∧ d x = 0) ∨
      (0 < d x ∧ d x ∣ D ∧
        d x*m x ≤ b x*T + 2*h x ∧ b x*T ≤ d x*m x + 2*h x ∧
        ∃ gap, tau0 ≤ gap ∧ T = (q-1)*m x+gap ∧ d x*gap ≤ 2*h x*(q+2)*T) := by
    intro x hx
    rcases input x hx with a|⟨a,lo,hi,rest⟩
    · exact Or.inl a
    · exact Or.inr ⟨a,prop x hx (by omega),lo,hi,rest⟩
  obtain ⟨P, lo, hi, bk⟩ := core m h d b T D tau0 q xs G H w inp ranks deficits
  exact ⟨D,P,pos,lo,hi,bk⟩

end Aggregate
#print axioms Aggregate.total
#print axioms Aggregate.piece
#print axioms Aggregate.omitted
#print axioms Aggregate.combine
#print axioms Aggregate.core

#print axioms Aggregate.commonMultiple
#print axioms Aggregate.coreExists
