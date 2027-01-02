import Std

/- Exponent arithmetic of the tail and cycle construction.
   Positions 0,...,h-1 form the tail. Positions h,...,h+m-1 are
   the cycle; edge 0 costs one and the closing edge costs d.
   No assumptions on the characteristic are needed for these counts. -/
namespace Tail

variable {r q m l h d : Nat}

def Least (r q m : Nat) : Prop :=
  0 < m ∧ r ≤ q*m*m ∧ ∀ j, 0 < j → r ≤ q*j*j → m ≤ j

theorem least_bounded (r q n : Nat) (hn : 0 < n) (hr : r ≤ q*n*n) :
    ∃ j, Least r q j ∧ j ≤ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : 0 < n ∧ r ≤ q*n*n
    · obtain ⟨j,H,hj⟩ := ih e.1 e.2
      exact ⟨j,H,by omega⟩
    · refine ⟨n+1,⟨by omega,hr,?_⟩,by omega⟩
      intro j hj hq
      apply Classical.byContradiction
      intro h
      have hn' : j ≤ n := by omega
      have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left q hn') hn'
      omega

theorem least_exists (hr : 3 ≤ r) (hq : 2 ≤ q) : ∃ j, Least r q j ∧ j < r := by
  have hp : 0 < r-1 := by omega
  have h1 := Nat.mul_le_mul_right (r-1) hq
  have h2 := Nat.le_mul_of_pos_right (q*(r-1)) hp
  obtain ⟨j,H,hj⟩ := least_bounded r q (r-1) hp (by omega)
  exact ⟨j,H,by omega⟩

def ceil (n b : Nat) : Nat := (n+b-1)/b

theorem round (n b : Nat) (hb : 0 < b) :
    n ≤ b * ceil n b ∧ b * ceil n b < n+b := by
  unfold ceil
  have hm := Nat.mod_add_div (n+b-1) b
  have hl := Nat.mod_lt (n+b-1) hb
  omega

structure Parameters (r q m l h d : Nat) : Prop where
  pos : 0 < m
  tail : 0 < h
  bound : h ≤ m
  loops : 0 < l
  limit : l < q*m
  split : r = l*m + h
  weight : 2 ≤ d
  kill : q*r ≤ l*d
  survive : 1 + (l-1)*d < q*r

theorem construct (hr : 3 ≤ r) (hq : 2 ≤ q) (hm : Least r q m) :
    let a := (r-1)/m
    let b := r-a*m
    Parameters r q m a b (q*m + ceil (q*b) a) := by
  let a := (r-1)/m
  let b := r-a*m
  let c := ceil (q*b) a
  change Parameters r q m a b (q*m+c)
  obtain ⟨j,hj,hjr⟩ := least_exists hr hq
  have hmj := hm.2.2 j hj.1 hj.2.1
  have hp := hm.1
  have ha : 0 < a := (Nat.div_pos (by omega) hp)
  have ha' : a < q*m := (Nat.div_lt_iff_lt_mul hp).2 (by have h := hm.2.1; omega)
  have hmul : a*m ≤ r-1 := Nat.div_mul_le_self (r-1) m
  have hmod := Nat.mod_add_div (r-1) m
  rw [Nat.mul_comm m] at hmod
  have hrem := Nat.mod_lt (r-1) hp
  have hsplit : r = a*m+b := by unfold b; omega
  have hmax : b ≤ m := by unfold b a; omega
  have hpos : 0 < b := by unfold b; omega
  have hq' := Nat.le_mul_of_pos_right q hp
  have hc : q*b ≤ a*c ∧ a*c < q*b+a := round (q*b) a ha
  have e : a*(q*m+c) + q*b = q*r + a*c := by
    rw [Nat.mul_add, Nat.mul_left_comm a q, Nat.add_right_comm, ← Nat.mul_add, ← hsplit]
  have e' : (a-1)*(q*m+c) + (q*m+c) = a*(q*m+c) := by
    rw [← Nat.succ_mul, show (a-1).succ=a by omega]
  exact ⟨hp,hpos,hmax,ha,ha',hsplit,by omega, by omega, by omega⟩

theorem size (p : Parameters r q m l h d) : m+h ≤ min (2*m) r := by
  have hb := p.bound
  have hs := p.split
  have hl := Nat.le_mul_of_pos_left m p.loops
  omega

/-- Unroll a path from position i for j steps, starting within
    [0,h+m). Each complete turn after entering the cycle costs d.
    The initial extra cost occurs only at the start of the tail. -/
def cost (m h d i j : Nat) : Nat :=
  (if i = 0 ∧ 0 < j then 1 else 0) + ((i+j-h)/m)*d

theorem first (p : Parameters r q m l h d) :
    cost m h d 0 (r-1) = 1 + (l-1)*d ∧ cost m h d 0 (r-1) < q*r := by
  have hs := p.split
  have hp := p.tail
  have hm := p.pos
  have hl := Nat.le_mul_of_pos_right l hm
  have hk := p.loops
  have hf : (0+(r-1)-h)/m = l-1 := by
    rw [Nat.div_eq_iff hm, Nat.sub_mul, Nat.one_mul]
    have hv := Nat.le_mul_of_pos_left m hk
    omega
  have hr : 0 < r-1 := by omega
  unfold cost
  rw [hf, ite_eq_left ⟨rfl,hr⟩]
  exact ⟨rfl,p.survive⟩

theorem other (p : Parameters r q m l h d) (i : Nat) (hi : 0 < i) :
    q*r ≤ cost m h d i (r-1) := by
  have hs := p.split
  have hb : l ≤ (i+(r-1)-h)/m := (Nat.le_div_iff_mul_le p.pos).2 (by omega)
  have hc := Nat.mul_le_mul_right d hb
  unfold cost
  have hx := p.kill
  omega

theorem last_step (p : Parameters r q m l h d) (i : Nat) :
    q*r ≤ cost m h d i r := by
  have hs := p.split
  have hb : l ≤ (i+r-h)/m := (Nat.le_div_iff_mul_le p.pos).2 (by omega)
  have hc := Nat.mul_le_mul_right d hb
  unfold cost
  have hx := p.kill
  omega

theorem tail_head (p : Parameters r q m l h d) : q*r+1 ≤ cost m h d 0 r := by
  have hs := p.split
  have hp := p.tail
  have hb : l ≤ (0+r-h)/m := (Nat.le_div_iff_mul_le p.pos).2 (by omega)
  have hc := Nat.mul_le_mul_right d hb
  unfold cost
  rw [ite_eq_left ⟨rfl, show 0 < r by omega⟩]
  have hx := p.kill
  omega

theorem cycle_end (p : Parameters r q m l h d) :
    q*r+1 ≤ cost m h d (m+h-1) r := by
  have hs := p.split
  have hp := p.tail
  have hb : l+1 ≤ (m+h-1+r-h)/m := by
    rw [Nat.le_div_iff_mul_le p.pos, Nat.succ_mul]
    omega
  have hc := Nat.mul_le_mul_right d hb
  rw [Nat.succ_mul] at hc
  have hd := p.weight
  have hx := p.kill
  unfold cost
  omega

end Tail

#print axioms Tail.Least
#print axioms Tail.least_bounded
#print axioms Tail.least_exists
#print axioms Tail.ceil
#print axioms Tail.round
#print axioms Tail.construct
#print axioms Tail.size
#print axioms Tail.cost
#print axioms Tail.first
#print axioms Tail.other
#print axioms Tail.last_step
#print axioms Tail.tail_head
#print axioms Tail.cycle_end
