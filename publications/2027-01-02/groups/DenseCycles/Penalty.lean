import Std

/- Dense batch arithmetic (lem:penalty). All errors and common-denominator
   estimates below are exact integer inequalities. -/
namespace DensePenalty

variable {q r a L W l h b u D : Nat}

theorem floor_bounds (hw : 0 < W) (ha : 2*W < a) (hl : 2 ≤ l)
    (hj : 0 < q*L - a/W*(l-1) - 1) :
    a*l < 4*q*L*W ∧ l < 2*q*L := by
  have hf := Nat.div_add_mod a W
  have hr := Nat.mod_lt a hw
  have ht : a ≤ 2*(W*(a/W)) := by omega
  have hp : 1 ≤ a/W := by
    have hc := Nat.le_of_mul_le_mul_left (show W*1 ≤ W*(a/W) by omega) hw
    exact hc
  have hj' : a/W*(l-1) < q*L := by omega
  have he : 1*(l-1) ≤ a/W*(l-1) := Nat.mul_le_mul_right _ hp
  constructor
  · calc
      _ ≤ 2*(W*(a/W))*(2*(l-1)) := Nat.mul_le_mul ht (by omega)
      _ = 4*W*(a/W*(l-1)) := by
        rw [show (4 : Nat) = 2*2 by decide]
        ac_rfl
      _ < 4*W*(q*L) := Nat.mul_lt_mul_of_pos_left hj' (by omega)
      _ = _ := by ac_rfl
  · rw [Nat.mul_assoc]; omega

theorem radius (hw : 0 < W) (ha : 2*W < a) (hl : 2 ≤ l)
    (hj : 0 < q*L - a/W*(l-1) - 1) (hm : l*(a+L) = r+W)
    (hh : h = L+2*W+2) : r ≤ 4*q*h*h := by
  obtain ⟨h1,h2⟩ := floor_bounds hw ha hl hj
  have h3 := Nat.mul_le_mul_right L (Nat.le_of_lt h2)
  rw [Nat.mul_add, Nat.mul_comm l a] at hm
  calc
    _ ≤ 4*q*L*W + 4*q*L*L := by
      simp only [Nat.mul_assoc] at h1 h3 ⊢
      omega
    _ = 4*q*L*(W+L) := by rw [Nat.mul_add]
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

theorem unit_cost (hq : 0 < q) (hu : u*u*q ≤ r) (hr : r ≤ 4*q*h*h) :
    u ≤ 2*h := by
  have ht : u*u ≤ (2*h)*(2*h) := by
    apply Nat.le_of_mul_le_mul_right _ hq
    calc
      _ ≤ _ := Nat.le_trans hu hr
      _ = _ := by
        rw [show (4 : Nat) = 2*2 by decide]
        ac_rfl
  apply Nat.le_of_not_lt
  intro hs
  exact (Nat.not_lt_of_ge ht) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hs)) (Nat.mul_lt_mul_of_pos_right hs (by omega)))

theorem deficit (ha : 2*W < a) (hl : 2 ≤ l) (hm : l*(a+L) = r+W)
    (hb : b = a-W-1) (hh : h = L+2*W+2) :
    0 < r-l*b ∧ r-l*b ≤ l*h := by
  have h1 : l*(b+(W+1)) = l*a := congrArg (l*·) (by omega)
  have h2 : l*(W+1) ≤ l*(2*W+2) := Nat.mul_le_mul_left _ (by omega)
  have h3 : 2*(W+1) ≤ l*(W+1) := Nat.mul_le_mul_right _ hl
  rw [Nat.mul_add] at h1 hm
  rw [hh, Nat.add_assoc, Nat.mul_add]
  omega

theorem scaled (hd : 0 < D) (hc : l ∣ D)
    (he : 0 < r-l*b ∧ r-l*b ≤ l*h) :
    D*b+1 ≤ r*(D/l) ∧ r*(D/l) ≤ D*b+D*h := by
  have hx : D/l*l = D := Nat.div_mul_cancel hc
  have hp : 0 < D/l := by
    by_cases hz : D/l = 0
    · rw [hz, Nat.zero_mul] at hx; omega
    · exact Nat.pos_of_ne_zero hz
  have hb : D*b = l*b*(D/l) := by
    rw [Nat.mul_comm (l*b), ← Nat.mul_assoc, hx]
  have hh : D*h = l*h*(D/l) := by
    rw [Nat.mul_comm (l*h), ← Nat.mul_assoc, hx]
  rw [hb, hh, ← Nat.add_mul]
  exact ⟨Nat.mul_lt_mul_of_pos_right (by omega) hp, Nat.mul_le_mul_right _ (by omega)⟩

/- A tuple records (denominator, pair count, excess). -/
def valid (q r : Nat) (p : Nat × Nat × Nat) : Prop :=
  ∃ a L W : Nat, 0 < W ∧ 2*W < a ∧ 2 ≤ p.1 ∧
    0 < q*L - a/W*(p.1-1) - 1 ∧ p.1*(a+L) = r+W ∧
    p.2.1 = a-W-1 ∧ p.2.2 = L+2*W+2

theorem aggregate (hq : 0 < q) (hu : u*u*q ≤ r) (hd : 0 < D)
    (ps : List (Nat × Nat × Nat))
    (hv : ∀ p ∈ ps, valid q r p ∧ p.1 ∣ D) :
    u*ps.length ≤ 2*(ps.map (fun p => p.2.2)).sum ∧
    D*(ps.map (fun p => p.2.1)).sum + ps.length ≤ r*(ps.map (fun p => D/p.1)).sum ∧
    r*(ps.map (fun p => D/p.1)).sum ≤
      D*(ps.map (fun p => p.2.1)).sum + D*(ps.map (fun p => p.2.2)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨⟨a,L,W,hw,ha,hl,hj,hm,hb,hh⟩,hc⟩ := hv p (by simp)
    have hu' := unit_cost hq hu (radius hw ha hl hj hm hh)
    have hs := scaled hd hc (deficit ha hl hm hb hh)
    have hi := ih (fun x h => hv x (List.mem_cons_of_mem p h))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

end DensePenalty

#print axioms DensePenalty.floor_bounds
#print axioms DensePenalty.radius
#print axioms DensePenalty.unit_cost
#print axioms DensePenalty.deficit
#print axioms DensePenalty.scaled
#print axioms DensePenalty.valid
#print axioms DensePenalty.aggregate
