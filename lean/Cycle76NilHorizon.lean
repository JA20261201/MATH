import Lean

/- Numerical rank relaxation only; no matrix or Jordan normal form is assumed. -/
namespace Cycle76NilHorizon

def tail (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (x-k) + tail k xs

theorem tail_zero (xs : List Nat) : tail 0 xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tail, ih]

theorem tail_concentrate (k : Nat) (xs : List Nat) :
    tail k xs ≤ xs.sum-k := by
  induction xs with
  | nil => simp [tail]
  | cons x xs ih => simp only [tail, List.sum_cons]; omega

theorem append_on_single_chain (J k : Nat) : tail k [J] = J-k := by simp [tail]

theorem all_raw_iff_total (b J : Nat) (xs : List Nat) :
    (∀ k, tail (b*k) xs ≤ b * tail k [J]) ↔ xs.sum ≤ b*J := by
  constructor
  · intro h
    simpa [tail_zero] using h 0
  · intro h k
    rw [append_on_single_chain, Nat.mul_sub]
    exact Nat.le_trans (tail_concentrate (b*k) xs) (Nat.sub_le_sub_right h (b*k))

theorem split_packet (b u r k : Nat) (hr : r < b) :
    r*((u+1)-k) + (b-r)*(u-k) = (b*u+r)-b*k := by
  by_cases hk : k ≤ u
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
    subst u
    have h₁ : k+m+1-k=m+1 := by omega
    have h₂ : k+m-k=m := by omega
    rw [h₁,h₂,Nat.mul_add,Nat.sub_mul,Nat.mul_add]
    have hm' := Nat.mul_le_mul_right m (Nat.le_of_lt hr)
    omega
  · have h₁ : u + 1 - k = 0 := by omega
    have h₂ : u - k = 0 := by omega
    have h₃ := Nat.mul_le_mul_left b (show u+1≤k by omega)
    simp [Nat.mul_add] at h₃
    simp [h₁,h₂]; omega

end Cycle76NilHorizon
namespace Cycle76NilHorizon

theorem tail_vanish {k : Nat} (z : List Nat) (h : ∀ v ∈ z, v ≤ k) : tail k z = 0 := by
  induction z with
  | nil => rfl
  | cons a z ih =>
    have ha := h a (by simp)
    have hz := ih (by intro v hv; exact h v (by simp [hv]))
    simp [tail, hz, Nat.sub_eq_zero_of_le ha]

theorem prefix_bound (m k : Nat) (z : List Nat) : (z.take m).sum ≤ m*k + tail k z := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    cases z with
    | nil => simp
    | cons x xs =>
      have h := ih xs
      simp only [List.take_succ_cons,List.sum_cons,Nat.succ_mul,tail]
      omega

theorem tail_attained (k : Nat) (z : List Nat) (hz : z.Pairwise (· ≥ ·)) :
    ∃ m, (z.take m).sum = m*k + tail k z := by
  induction z with
  | nil => exact ⟨0,by simp [tail]⟩
  | cons a z ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hz
    by_cases h : a ≤ k
    · exact ⟨0,by simp [tail,Nat.sub_eq_zero_of_le h,tail_vanish z (by intro v hv; exact Nat.le_trans (ha v hv) h)]⟩
    · obtain ⟨m,hm⟩ := ih hs
      exact ⟨m+1,by simp only [List.take_succ_cons,List.sum_cons,Nat.succ_mul,tail]; omega⟩

theorem prefix_attained (m : Nat) (z : List Nat) (hz : z.Pairwise (· ≥ ·)) :
    ∃ k ≤ z.headD 0, (z.take m).sum = m*k + tail k z := by
  induction m generalizing z with
  | zero =>
    cases z with
    | nil => exact ⟨0,by simp,by simp [tail]⟩
    | cons a z =>
      have ha := (List.pairwise_cons.mp hz).1
      exact ⟨a,by simp,by simp [tail,tail_vanish z ha]⟩
  | succ m ih =>
    cases z with
    | nil => exact ⟨0,by simp,by simp [tail]⟩
    | cons a z =>
      obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hz
      obtain ⟨k,hk,hm⟩ := ih z hs
      have hhead : z.headD 0 ≤ a := by
        cases z with
        | nil => simp
        | cons t ts => exact ha t (by simp)
      have hka := Nat.le_trans hk hhead
      exact ⟨k,hka,by simp only [List.take_succ_cons,List.sum_cons,Nat.succ_mul,tail]; omega⟩

theorem all_horizons_iff_prefixes (x y : List Nat)
    (hx : x.Pairwise (· ≥ ·)) (hy : y.Pairwise (· ≥ ·)) :
    (∀ k, tail k x ≤ tail k y) ↔ (∀ m, (x.take m).sum ≤ (y.take m).sum) := by
  constructor
  · intro h m
    obtain ⟨k,_,hm⟩ := prefix_attained m y hy
    have h₁ := prefix_bound m k x
    have h₂ := h k
    omega
  · intro h k
    obtain ⟨m,hm⟩ := tail_attained k x hx
    have h₁ := prefix_bound m k y
    have h₂ := h m
    omega
end Cycle76NilHorizon

namespace Cycle76NilHorizon

def parts (b : Nat) : List (Nat × Nat) → List Nat
| [] => []
| (u,r) :: rest => List.replicate r (u+1) ++ List.replicate (b-r) u ++ parts b rest

def duplicate (b : Nat) : List Nat → List Nat
| [] => []
| v :: vs => List.replicate b v ++ duplicate b vs

theorem tail_append (k : Nat) (x y : List Nat) : tail k (x++y) = tail k x + tail k y := by
  induction x with
  | nil => simp [tail]
  | cons a x ih => simp [tail,ih,Nat.add_assoc]

theorem tail_replicate (k n a : Nat) : tail k (List.replicate n a) = n*(a-k) := by
  induction n with
  | zero => simp [tail]
  | succ n ih => simp [List.replicate_succ,tail,ih,Nat.succ_mul,Nat.add_comm]

theorem tail_duplicate (k b : Nat) (vs : List Nat) : tail k (duplicate b vs) = b*tail k vs := by
  induction vs with
  | nil => simp [duplicate,tail]
  | cons v vs ih => simp [duplicate,tail,tail_append,tail_replicate,ih,Nat.mul_add]

theorem tail_parts (k b : Nat) (vs : List (Nat × Nat)) (hr : ∀ v ∈ vs, v.2 < b) :
    tail k (parts b vs) = tail (b*k) (vs.map (fun v => b*v.1+v.2)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨u,r⟩ := v
    have h := hr (u,r) (by simp)
    have ht := ih (by intro w hw; exact hr w (by simp [hw]))
    simp [parts,tail,tail_append,tail_replicate,ht,← Nat.add_assoc,split_packet b u r k h]

theorem tail_perm (k : Nat) {xs ys : List Nat} (hp : xs.Perm ys) : tail k xs = tail k ys := by
  induction hp with
  | nil => rfl
  | cons a p hp => simp [tail,hp]
  | swap a b l => simp [tail]; omega
  | trans h₁ h₂ e₁ e₂ => exact e₁.trans e₂

theorem raw_packet_iff_prefixes (b : Nat) (v : List (Nat × Nat)) (c X Y : List Nat)
    (hr : ∀ i ∈ v, i.2 < b) (hX : (parts b v).Perm X) (hY : (duplicate b c).Perm Y)
    (sx : X.Pairwise (· ≥ ·)) (sy : Y.Pairwise (· ≥ ·)) :
    (∀ k, tail (b*k) (v.map (fun w => b*w.1+w.2)) ≤ b*tail k c) ↔
    (∀ m, (X.take m).sum ≤ (Y.take m).sum) := by
  rw [← all_horizons_iff_prefixes X Y sx sy]
  simp only [← tail_perm _ hX, ← tail_perm _ hY, tail_parts _ _ _ hr, tail_duplicate]

end Cycle76NilHorizon

#print axioms Cycle76NilHorizon.tail_zero
#print axioms Cycle76NilHorizon.tail_concentrate
#print axioms Cycle76NilHorizon.append_on_single_chain
#print axioms Cycle76NilHorizon.all_raw_iff_total
#print axioms Cycle76NilHorizon.split_packet
#print axioms Cycle76NilHorizon.tail_vanish
#print axioms Cycle76NilHorizon.prefix_bound
#print axioms Cycle76NilHorizon.tail_attained
#print axioms Cycle76NilHorizon.prefix_attained
#print axioms Cycle76NilHorizon.all_horizons_iff_prefixes
#print axioms Cycle76NilHorizon.tail_append
#print axioms Cycle76NilHorizon.tail_replicate
#print axioms Cycle76NilHorizon.tail_duplicate
#print axioms Cycle76NilHorizon.tail_parts
#print axioms Cycle76NilHorizon.tail_perm
#print axioms Cycle76NilHorizon.raw_packet_iff_prefixes
