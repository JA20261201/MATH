import Std

namespace Quotas

/-- A residual component set of size t has rank at least r.
At most one rank is lost in imposing an additional affine constraint,
and the discarded c-t components count freely. If c≥2, the resulting
available rank is at least half of c (rounded upward). -/
theorem half_rank (c t r rp : Nat)
    (hc : 2 ≤ c) (ht : t ≤ c)
    (hr : t = 0 ∨ 2*t < 3*r) (hp : r ≤ rp+1) :
    c ≤ 2*(rp+(c-t)) := by
  rcases hr with hz | hr
  · omega
  · omega

/-- Add the slot capacities over the actual list of remaining slots.
No assumption of equal ranks is needed. -/
theorem double_sum {I : Type} (slots : List I) (rank : I → Nat)
    (c : Nat) (h : ∀ j ∈ slots, c ≤ 2*rank j) :
    slots.length*c ≤ 2*(slots.map rank).sum := by
  induction slots with
  | nil => simp
  | cons j rest ih =>
    have hj := h j (by simp)
    have hr := ih (fun i hi => h i (List.mem_cons_of_mem j hi))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- Two remaining slots per unit of common demand suffice if each
slot has doubled capacity at least the size c of the component set. -/
theorem quota_transfer {I : Type} (slots : List I) (rank : I → Nat)
    (c l : Nat) (hlen : 2*l ≤ slots.length)
    (h : ∀ j ∈ slots, c ≤ 2*rank j) :
    c*l ≤ (slots.map rank).sum := by
  have hsum := double_sum slots rank c h
  have hm := Nat.mul_le_mul_right c hlen
  rw [Nat.mul_assoc, Nat.mul_comm l c] at hm
  omega

/-- Specialization of quota_transfer to the projected ranks and
free components of each slot. -/
theorem residual_quota {I : Type} (slots : List I)
    (c l : Nat) (t r rp : I → Nat)
    (hc : 2 ≤ c) (hlen : 2*l ≤ slots.length)
    (ht : ∀ j ∈ slots, t j ≤ c)
    (hr : ∀ j ∈ slots, t j = 0 ∨ 2*t j < 3*r j)
    (hp : ∀ j ∈ slots, r j ≤ rp j+1) :
    c*l ≤ (slots.map (fun j => rp j+(c-t j))).sum := by
  apply quota_transfer slots _ c l hlen
  intro j hj
  exact half_rank c (t j) (r j) (rp j) hc (ht j hj) (hr j hj) (hp j hj)

/-- For a singleton, count the actual slots of zero rank. Every
nonzero slot contributes at least one unit. -/
theorem length_le_sum_add_zero {I : Type} (slots : List I) (rank : I → Nat) :
    slots.length ≤ (slots.map rank).sum +
      (slots.filter (fun j => rank j == 0)).length := by
  induction slots with
  | nil => simp
  | cons j rest ih =>
    by_cases h : rank j = 0
    · simp [h] at *
      omega
    · have hp : 0 < rank j := Nat.pos_of_ne_zero h
      simp [h] at *
      omega

/-- If rank vanishes on at most s slots, the singleton demand is
covered with two slots per unit of demand and l≥s. -/
theorem singleton_quota {I : Type} (slots : List I) (rank : I → Nat)
    (s l : Nat) (hlen : 2*l ≤ slots.length) (hs : s ≤ l)
    (hz : (slots.filter (fun j => rank j == 0)).length ≤ s) :
    l ≤ (slots.map rank).sum := by
  have hsum := length_le_sum_add_zero slots rank
  omega

/-- Clean-slot budget after reserving s+1 slots. -/
theorem gate_reserve_next (a p s : Nat)
    (h : p+2*(s+2) ≤ a) :
    2*(s+1) ≤ a+s-p-(s+1) := by omega

/-- Clean-slot budget after reserving s slots. -/
theorem gate_reserve_current (a p s : Nat)
    (h : p+2*(s+2) ≤ a) :
    2*(s+2) ≤ a+s-p-s := by omega

#print axioms Quotas.half_rank
#print axioms Quotas.double_sum
#print axioms Quotas.quota_transfer
#print axioms Quotas.residual_quota
#print axioms Quotas.length_le_sum_add_zero
#print axioms Quotas.singleton_quota
#print axioms Quotas.gate_reserve_next
#print axioms Quotas.gate_reserve_current

end Quotas
