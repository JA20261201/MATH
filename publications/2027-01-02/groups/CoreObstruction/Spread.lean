import Std

/- thm:spread. Arithmetic of an ordered weight sequence and an excluded
   low-rank rectangle. Lattice theory and the rank support estimate enter
   as explicit hypotheses. Indices are zero based. -/
namespace Spread

theorem floorGap {T q m j tau : Nat} (hm : 0 < m)
    (ht : T = (q-1)*m + tau) :
    j*T/m = j*(q-1) + j*tau/m := by
  rw [ht, Nat.mul_add, show j * ((q-1)*m) = j*(q-1)*m by ac_rfl,
      Nat.add_comm (j*(q-1)*m), Nat.add_mul_div_right _ _ hm, Nat.add_comm]

theorem rectangleSize {m i k : Nat} (hi : i+k < m) :
    i + (m-(i+k+1)) = m-k-1 := by omega

theorem jump (a : Nat → Nat) {m k u v i : Nat}
    (mono : ∀ x y, x ≤ y → y < m → a x ≤ a y)
    (hi : i+k < m)
    (rank : ∀ row col, row < m → col ≤ m →
        (∀ x y, x ≤ row → col ≤ y → y < m → v+a x < u+a y) →
        m-k ≤ col + (m-(row+1))) :
    u+a i ≤ v+a (i+k) := by
  apply Nat.le_of_not_gt
  intro h
  have cap := rank (i+k) i hi (by omega) (by
    intro x y hx hy hym
    have b := mono x (i+k) hx hi
    have c := mono i y hy hym
    omega)
  rw [rectangleSize hi] at cap
  omega

theorem spread (a : Nat → Nat) {m h T q tau : Nat}
    (hm : 0 < m) (ht : T = (q-1)*m+tau)
    (mono : ∀ x y, x ≤ y → y < m → a x ≤ a y)
    (rank : ∀ j row col, 0 < j → row < m → col ≤ m →
        (∀ x y, x ≤ row → col ≤ y → y < m →
          j*(q-1)+a x < j*T/m+a y) →
        m-j*h ≤ col + (m-(row+1))) (j i : Nat)
    (hj : 0 < j) (hi : i+j*h < m) :
    a i + j*tau/m ≤ a (i+j*h) := by
  have b := jump a mono hi (rank j · · hj)
  rw [floorGap hm ht] at b
  omega

theorem pointLower (a : Nat → Nat) {m h tau : Nat}
    (_hh : 0 < h) (_hm : 0 < m)
    (jump : ∀ j i, 0 < j → i+j*h < m → a i+j*tau/m ≤ a (i+j*h))
    (l : Nat) (hl : l < m) : (l/h)*tau/m ≤ a l := by
  by_cases hz : l/h = 0
  · simp [hz]
  have e : l%h+(l/h)*h = l := by rw [Nat.add_comm, Nat.mul_comm]; exact Nat.div_add_mod l h
  have b := jump (l/h) (l%h) (Nat.pos_of_ne_zero hz) (by rw [e]; exact hl)
  rw [e] at b
  omega

def weightSum (a : Nat → Nat) (n : Nat) := ((List.range n).map a).sum

theorem sumSucc (a : Nat → Nat) (n : Nat) :
    weightSum a (n+1) = weightSum a n + a n := by
  simp [weightSum, List.range_succ, List.map_append, List.sum_append]

theorem sumTail (a : Nat → Nat) (b : Nat) (n : Nat)
    (K : Nat) (bound : ∀ l, b ≤ l → l < n → K ≤ a l) :
    (n-b)*K ≤ weightSum a n := by
  induction n with
  | zero => simp [weightSum]
  | succ n ih =>
    rw [sumSucc]
    have p := ih (fun l h hl => bound l h (by omega))
    by_cases hn : b ≤ n
    · have p' := bound n hn (by omega)
      rw [show n+1-b = n-b+1 by omega, Nat.add_mul]
      omega
    · have e : n+1-b=0 := by omega
      simp [e]

theorem halfTail (a : Nat → Nat) {h m tau : Nat}
    (hh : 0 < h) (hm : 0 < m)
    (jump : ∀ j i, 0 < j → i+j*h < m → a i+j*tau/m ≤ a (i+j*h)) :
    (m-m/2) * ((m/(2*h))*tau/m) ≤ weightSum a m := by
  have hd := Nat.div_mul_le_self m (2*h)
  have hmul : (m/(2*h))*h ≤ m/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    simpa only [Nat.mul_assoc, Nat.mul_comm h 2] using hd
  apply sumTail a (m/2) m _
  intro l hl hlt
  have hj : m/(2*h) ≤ l/h :=
    (Nat.le_div_iff_mul_le hh).mpr (Nat.le_trans hmul hl)
  exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right tau hj))
    (pointLower a hh hm jump l hlt)

theorem floorDouble {x y : Nat} (hy : 0 < y) (hxy : y ≤ x) :
    x ≤ 2*y*(x/y) := by
  have d := Nat.div_add_mod x y
  have r := Nat.mod_lt x hy
  have p : 1 ≤ x/y := (Nat.le_div_iff_mul_le hy).mpr (by simpa using hxy)
  have b := Nat.mul_le_mul_left y p
  rw [Nat.mul_one] at b
  rw [show 2*y*(x/y) = y*(x/y)+y*(x/y) by
    rw [show 2*y = y+y by omega, Nat.add_mul]]
  omega

theorem quantitative (a : Nat → Nat) {h m tau : Nat}
    (hh : 0 < h) (hm : 0 < m) (hmh : 2*h ≤ m) (ht : 4*h ≤ tau)
    (jump : ∀ j i, 0 < j → i+j*h < m → a i+j*tau/m ≤ a (i+j*h)) :
    m*tau ≤ 16*h*weightSum a m := by
  let j := m/(2*h)
  let K := j*tau/m
  have b : m ≤ 4*h*j := by
    have k := floorDouble (x := m) (y := 2*h) (by omega) hmh
    simpa only [j, ← Nat.mul_assoc, show 2*2 = 4 by decide] using k
  have bt : m ≤ j*tau := by
    exact Nat.le_trans b (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left j ht)
  have c : j*tau ≤ 2*m*K := floorDouble hm bt
  have bd := halfTail a hh hm jump
  have e : m ≤ 2*(m-m/2) := by
    have e' := Nat.div_mul_le_self m 2
    omega
  have s1 := Nat.mul_le_mul_right tau b
  have s2 := Nat.mul_le_mul_left (4*h) c
  have s3 := Nat.mul_le_mul_right K e
  have s4 := Nat.mul_le_mul_left (8*h) s3
  have s5 := Nat.mul_le_mul_left (16*h) bd
  have p2 : 4*h*j*tau ≤ 8*h*m*K := by
    have ee : 8*h*m*K = (4*h)*(2*m*K) := by
      rw [show 8*h = 4*h*2 by omega]
      ac_rfl
    rw [ee, show 4*h*j*tau = (4*h)*(j*tau) by ac_rfl]
    exact s2
  have p4 : 8*h*m*K ≤ 16*h*((m-m/2)*K) := by
    have ee : 16*h*((m-m/2)*K) = (8*h)*(2*(m-m/2)*K) := by
      rw [show 16*h = 8*h*2 by omega]
      ac_rfl
    rw [ee, show 8*h*m*K = (8*h)*(m*K) by ac_rfl]
    exact s4
  exact Nat.le_trans s1 (Nat.le_trans p2 (Nat.le_trans p4 s5))

end Spread
#print axioms Spread.floorGap
#print axioms Spread.rectangleSize
#print axioms Spread.jump
#print axioms Spread.spread
#print axioms Spread.pointLower
#print axioms Spread.weightSum
#print axioms Spread.sumSucc
#print axioms Spread.sumTail
#print axioms Spread.halfTail
#print axioms Spread.floorDouble
#print axioms Spread.quantitative
