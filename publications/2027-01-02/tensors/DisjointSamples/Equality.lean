import Std

namespace Equality

def cap (L : Nat) : Nat := ((L+1)*(L+1))/4

theorem cap_odd (q : Nat) (hq : 1≤q) : cap (2*q-1)=q*q := by
  unfold cap
  have h : 2*q-1+1=2*q := by omega
  rw [h]
  have he : (2*q)*(2*q)=4*(q*q) := by
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [he,Nat.mul_div_cancel_left _ (by decide : 0<4)]

theorem cap_even (q : Nat) : cap (2*q)=q*q+q := by
  unfold cap
  have he : (2*q+1)*(2*q+1)=4*(q*q+q)+1 := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.one_mul,Nat.mul_one]
    simp only [show 2*2=4 by decide]
    omega
  rw [he,Nat.mul_add_div (by decide : 0<4)]
  omega

/-- A maximizing degree on either of the two balanced lengths has
d+1 at least q. The lower half of the square is excluded by a
strict positive squared difference (or t(t+1) on the even length). -/
theorem maximizer_lower (q L d : Nat) (hq : 1≤q)
    (hL : L=2*q-1 ∨ L=2*q)
    (hmax : (d+1)*(L-d)=cap L) : q≤d+1 := by
  apply Nat.le_of_not_gt
  intro hlt
  let x := d+1
  let t := q-x
  have he : q=x+t := by dsimp [x,t]; omega
  have ht : 0<t := by dsimp [x,t]; omega
  rcases hL with hL | hL
  · rw [hL,cap_odd q hq] at hmax
    have hd : 2*q-1-d=q+t := by dsimp [x,t]; omega
    rw [hd] at hmax
    change x*(q+t)=q*q at hmax
    have hi : x*(q+t)+t*t=q*q := by
      rw [he]
      simp only [Nat.mul_add,Nat.add_mul]
      simp [Nat.mul_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have hp := Nat.mul_pos ht ht
    omega
  · rw [hL,cap_even] at hmax
    have hd : 2*q-d=q+t+1 := by dsimp [x,t]; omega
    rw [hd] at hmax
    change x*(q+t+1)=q*q+q at hmax
    have hi : x*(q+t+1)+t*(t+1)=q*q+q := by
      rw [he]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
      simp [Nat.mul_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have hp := Nat.mul_pos ht (show 0<t+1 by omega)
    omega

/-- Uniform per-item lower bounds sum over the actual list. -/
theorem sum_lower {T : Type} (xs : List T) (f : T → Nat) (q : Nat)
    (h : ∀ i ∈ xs, q≤f i) : xs.length*q≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons i rest ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    change (rest.length+1)*q≤f i+(rest.map f).sum
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- Equality of the sum at the per-item lower bound forces every
item to be exactly on that bound. -/
theorem sum_lower_saturates {T : Type} (xs : List T) (f : T → Nat) (q : Nat)
    (h : ∀ i ∈ xs, q≤f i)
    (hs : (xs.map f).sum≤xs.length*q) :
    ∀ i ∈ xs, f i=q := by
  induction xs with
  | nil => simp
  | cons i rest ih =>
    have hi := h i (by simp)
    have ht : ∀ j ∈ rest, q≤f j := fun j hj => h j (by simp [hj])
    have H := sum_lower rest f q ht
    change f i+(rest.map f).sum≤(rest.length+1)*q at hs
    rw [Nat.add_mul,Nat.one_mul] at hs
    have hei : f i=q := by omega
    have hs' : (rest.map f).sum≤rest.length*q := by omega
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hei
    · exact ih ht hs' j hj

/-- At threshold equality, the first b maximal degrees must all be
q−1, even when the even-length local maximum admits another degree. -/
theorem first_degrees (q b L : Nat) (ds : List Nat)
    (hq : 1≤q) (_hb : 1≤b)
    (hL : L=2*q-1 ∨ L=2*q) (hlen : ds.length=b)
    (hmax : ∀ d ∈ ds, (d+1)*(L-d)=cap L)
    (hsum : (ds.map (fun d => d+1)).sum≤b*q) :
    ∀ d ∈ ds, d=q-1 := by
  have H := sum_lower_saturates ds (fun d => d+1) q
    (fun d hd => maximizer_lower q L d hq hL (hmax d hd))
    (by rwa [hlen])
  intro d hd
  have he := H d hd
  omega

/-- Once n=bq, an additional low-degree column contributes too
much when q≥2. -/
theorem no_extra (q b L n s : Nat) (hq : 2≤q)
    (hL : L=2*q-1 ∨ L=2*q) (hn : n=b*q)
    (H : n+L*s≤b*q+q*s) : s=0 := by
  by_cases hs : s=0
  · exact hs
  · have hlt : q<L := by rcases hL with h | h <;> omega
    have hp : 0<s := by omega
    have hm := Nat.mul_lt_mul_of_pos_right hlt hp
    omega

/-- A finite family of local upper bounds that is saturated in
total is saturated at each member. Duplicates do not matter. -/
theorem sum_upper_saturates {T : Type} (xs : List T) (f g : T → Nat)
    (h : ∀ i ∈ xs, f i≤g i)
    (hs : (xs.map g).sum≤(xs.map f).sum) :
    ∀ i ∈ xs, f i=g i := by
  have mono (ys : List T) (hy : ∀ i ∈ ys, f i≤g i) :
      (ys.map f).sum≤(ys.map g).sum := by
    induction ys with
    | nil => simp
    | cons i rest ih =>
      exact Nat.add_le_add (hy i (by simp)) (ih (fun j hj => hy j (by simp [hj])))
  induction xs with
  | nil => simp
  | cons i rest ih =>
    have hi := h i (by simp)
    have ht : ∀ j ∈ rest, f j≤g j := fun j hj => h j (by simp [hj])
    have H := mono rest ht
    change g i+(rest.map g).sum≤f i+(rest.map f).sum at hs
    have hei : f i=g i := by omega
    have hs' : (rest.map g).sum≤(rest.map f).sum := by omega
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hei
    · exact ih ht hs' j hj

#print axioms Equality.cap_odd
#print axioms Equality.cap_even
#print axioms Equality.maximizer_lower
#print axioms Equality.sum_lower
#print axioms Equality.sum_lower_saturates
#print axioms Equality.first_degrees
#print axioms Equality.no_extra
#print axioms Equality.sum_upper_saturates

end Equality
