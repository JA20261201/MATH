import Lean

/- Finite-list arithmetic for the simultaneous packet envelope. The group
   interpretation and optional unequal-ceiling extremizer are written proofs. -/
namespace Cycle75SmithPackets

def capped (s : Nat) : List Nat → Nat
| [] => 0
| w :: ws => min s w + capped s ws

def tall (b : Nat) : List Nat → Nat
| [] => 0
| w :: ws => (if b≤w then 1 else 0) + tall b ws

theorem clipped_tall (b : Nat) (ws : List Nat) : b * tall b ws ≤ capped b ws := by
  induction ws with
  | nil => simp [tall,capped]
  | cons w ws ih =>
    by_cases h : b≤w
    · simp [tall,capped,h,Nat.mul_add,Nat.min_eq_left h]; omega
    · simp [tall,capped,h]; omega

theorem envelope_raw (b s : Nat) (hs : b≤s) (ws : List Nat) :
    capped s ws ≤ capped b ws + (s-b)*tall b ws := by
  induction ws with
  | nil => simp [tall,capped]
  | cons w ws ih =>
    by_cases h : b≤w
    · simp [tall,capped,h,Nat.mul_add,Nat.min_eq_left h]; omega
    · simp [tall,capped,h]; omega

theorem envelope_budget (b s p r : Nat) (hs : b≤s) (ws : List Nat)
    (hr : r<b) (h : capped b ws ≤ b*p+r) :
    capped s ws ≤ p*s+r := by
  have hm := clipped_tall b ws
  have ht : tall b ws ≤ p := by
    by_cases hx : tall b ws ≤ p
    · exact hx
    have hstep : p+1 ≤ tall b ws := by omega
    have hb := Nat.mul_le_mul_left b hstep
    simp [Nat.mul_add] at hb
    omega
  have hprod := Nat.mul_le_mul_left (s-b) ht
  have hbound := envelope_raw b s hs ws
  have hsum : (s-b)*p+b*p=s*p := by
    rw [← Nat.add_mul]; have h : s-b+b=s := by omega
    rw [h]
  rw [Nat.mul_comm p s]; omega

theorem cap_append (s : Nat) (x y : List Nat) :
    capped s (x++y)=capped s x+capped s y := by
  induction x with
  | nil => simp [capped]
  | cons a x ih => simp [capped,ih,Nat.add_assoc]

theorem cap_replicate (s k w : Nat) : capped s (List.replicate k w) = k*min s w := by
  induction k with
  | zero => simp [capped]
  | succ k ih => simp [List.replicate_succ,capped,ih,Nat.succ_mul,Nat.add_comm]

-- z heights equal a+1, p-z heights equal a, and one partial r.
-- This one list maximizes simultaneously at every integer s≥b.
def balanced (p z a r : Nat) : List Nat :=
  (List.replicate (p-z) a) ++ (List.replicate z (a+1)) ++ [r]

theorem balanced_profile (p z a r s : Nat) (hz : z≤p) (hr : r≤s) :
    capped s (balanced p z a r)=min (p*a+z+r) (p*s+r) := by
  simp [balanced,cap_append,cap_replicate,capped,Nat.min_eq_right hr]
  have hcnt : p-z+z=p := by omega
  by_cases h : s≤a
  · have h' : s≤a+1 := by omega
    rw [Nat.min_eq_left h,Nat.min_eq_left h']
    have hs := Nat.mul_le_mul_left p h
    have heq : (p-z)*s+z*s=p*s := by rw [← Nat.add_mul,hcnt]
    omega
  · have h' : a+1≤s := by omega
    have ha : a≤s := by omega
    rw [Nat.min_eq_right ha,Nat.min_eq_right h',Nat.mul_add,Nat.mul_one]
    have hmix : (p-z)*a+z*a=p*a := by rw [← Nat.add_mul,hcnt]
    have hu := Nat.mul_le_mul_left p h'
    rw [Nat.mul_add,Nat.mul_one] at hu
    omega

end Cycle75SmithPackets
#print axioms Cycle75SmithPackets.clipped_tall
#print axioms Cycle75SmithPackets.envelope_raw
#print axioms Cycle75SmithPackets.envelope_budget
#print axioms Cycle75SmithPackets.cap_append
#print axioms Cycle75SmithPackets.cap_replicate
#print axioms Cycle75SmithPackets.balanced_profile
