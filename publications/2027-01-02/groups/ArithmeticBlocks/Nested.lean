import Std

/- Two-stage CRT packing with supplied residue rows and binary expansions.
   Arithmetic proves positivity, numerator identities, rounded output
   range and variable-capacity exact cuts. -/
namespace Nested

def ceilDiv (x y : Nat) := (x+y-1)/y

theorem ceilSpec {x y : Nat} (hy : 0 < y) :
    x ≤ ceilDiv x y * y ∧ ceilDiv x y * y < x+y := by
  have h := Nat.mod_add_div (x+y-1) y
  have h' := Nat.mod_lt (x+y-1) hy
  rw [Nat.mul_comm y] at h
  unfold ceilDiv
  omega

variable {n B P N T g M : Nat}

theorem scale {h : Nat} (hh : 1 ≤ h) (hg : 0 < g) (ht : g ≤ T)
    (cb : B = ceilDiv (32*h*T) g) : 32*h ≤ B ∧ B*g ≤ 33*h*T := by
  obtain ⟨lo, hi⟩ := ceilSpec (x := 32*h*T) hg
  rw [←cb] at lo hi
  have hhT : T ≤ h*T := by simpa using Nat.mul_le_mul_right T hh
  exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul_left (32*h) ht) lo) hg,
    by grind⟩

theorem weighted {C : Nat} (hp : T < P) (hb : 0 < B) (hc : 0 < C) (ht : 0 < T)
    (cn : N = ceilDiv ((g+M)*B*(C*P)) T) :
    (g+M)*(B*C*P) ≤ N*T ∧ N*T < (g+M+1)*(B*C*P) := by
  obtain ⟨lo, hi⟩ := ceilSpec (x := (g+M)*B*(C*P)) ht
  rw [←cn] at lo hi
  have bp : P ≤ B*C*P := by
    have hbc := Nat.mul_pos hb hc
    simpa using Nat.mul_le_mul_right P hbc
  grind

theorem bounds {h C : Nat} (hh : 1 ≤ h) (hg : 0 < g) (ht : g ≤ T) (hp : T < P)
    (hc : 0 < C) (hm : M ≤ g) (cb : B = ceilDiv (32*h*T) g)
    (cn : N = ceilDiv ((g+M)*B*(C*P)) T) :
    32*h*C*P ≤ N ∧ N ≤ 67*h*C*P := by
  obtain ⟨_,bk⟩ := scale hh hg ht cb
  have ht' := Nat.lt_of_lt_of_le hg ht
  obtain ⟨lo, hi⟩ := ceilSpec (x := (g+M)*B*(C*P)) ht'
  rw [←cn] at lo hi
  obtain ⟨bl,_⟩ := ceilSpec (x := 32*h*T) hg
  rw [←cb] at bl
  have bl' := Nat.mul_le_mul_right (C*P) bl
  have ml := Nat.mul_le_mul_right (C*P) (Nat.mul_le_mul_right B
    (show g ≤ g+M by omega))
  have mu := Nat.mul_le_mul_right (C*P) (Nat.mul_le_mul_right B hm)
  have bu := Nat.mul_le_mul_right (C*P) bk
  have h1 : T ≤ h*C*P*T := by
    have hnp := Nat.mul_pos (Nat.mul_pos hh hc) (Nat.zero_lt_of_lt hp)
    simpa using Nat.mul_le_mul_right T hnp
  constructor
  · apply Nat.le_of_mul_le_mul_right _ ht'
    grind
  · apply Nat.le_of_mul_le_mul_right _ ht'
    grind

theorem sumBound {xs : List Nat} (h : ∀ x ∈ xs, x ≤ P) :
    xs.sum ≤ xs.length * P := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem inner {C h y : Nat} {xs : List Nat} (hc : 0 < C) (hy : y < C)
    (hc' : xs.length < h) (hr : ∀ x ∈ xs, x < C)
    (crt : C ∣ (h*C+y)-xs.sum) :
    ∃ z, h*C+y = z*C+xs.sum ∧ 1 ≤ z ∧ z ≤ h := by
  have xbound := Nat.le_trans (sumBound (xs := xs) (P := C)
    (fun x hx => Nat.le_of_lt (hr x hx))) (Nat.mul_le_mul_right C (show xs.length ≤ h-1 by omega))
  obtain ⟨z, hz⟩ := crt
  rw [Nat.mul_comm C] at hz
  have hmul : (h-1)*C+C = h*C := by
    rw [← Nat.succ_mul]
    congr
    omega
  refine ⟨z, by omega, ?_, ?_⟩
  · by_cases k : z = 0
    · simp [k] at hz
      omega
    · omega
  · by_cases k : z ≤ h
    · exact k
    · have hm := Nat.mul_le_mul_right C (show h+1 ≤ z by omega)
      rw [Nat.add_mul] at hm
      omega

theorem outer {h C : Nat} {xs : List Nat}
    (hp : 0 < P) (bound : xs.sum ≤ (h+1)*C*P)
    (lo : 32*h*C*P ≤ N) (hi : N ≤ 67*h*C*P)
    (hh : 1 ≤ h) (crt : P ∣ N-xs.sum) :
    ∃ R, N = R*P+xs.sum ∧ R ≤ 67*h*C := by
  have hle : h+1 ≤ 32*h := by omega
  have hbound := Nat.mul_le_mul_right P (Nat.mul_le_mul_right C hle)
  obtain ⟨R, hr⟩ := crt
  rw [Nat.mul_comm P] at hr
  have eq : N = R*P+xs.sum := by omega
  exact ⟨R,eq,Nat.le_of_mul_le_mul_right (by omega) hp⟩

def innerPieces (C h j : Nat) (xs : List Nat) := (j*C+xs.sum)*h

theorem cleared {C h j : Nat} {xs : List Nat} :
    innerPieces C h j xs = j*C*h + (xs.map (· * h)).sum := by
  unfold innerPieces
  rw [Nat.add_mul]
  congr 1
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.add_mul, ih]

theorem nestedSum {C : Nat} {rows : List (Nat × Nat × List Nat)} :
    (rows.map (fun (h,j,xs) => innerPieces C h j xs)).sum =
    (rows.map (fun (h,j,_) => j*C*h)).sum +
    (rows.map (fun (h,_,xs) => (xs.map (· * h)).sum)).sum := by
  induction rows with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,j,ys⟩ := x
    simp only [List.map_cons, List.sum_cons, ih]
    have hx := cleared (C := C) (h := h) (j := j) (xs := ys)
    omega

/- The following uses a supplied count and lower denominator estimate.
   Once local block maxima have been rounded with error at most four,
   these provide the remaining exact cut budget. -/
theorem roundingRoom {D m u n h R : Nat}
    (hd : 0 < D) (count : u ≤ 4*n*h*h)
    (num : (g+16*n*h*h)*D ≤ N*T ∧ N*T < (g+16*n*h*h+1)*D)
    (w : m*D ≤ N*T ∧ N*T ≤ (m+4*u)*D)
    (room : 16*n*h*h ≤ R) : g ≤ m ∧ m-g ≤ R := by
  have a := Nat.le_of_mul_le_mul_right (Nat.le_trans num.1 w.2) hd
  have b := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt w.1 num.2)
  have c : 4*u ≤ 16*n*h*h := by grind
  omega

theorem outerNumerator {C R : Nat} {rows : List (Nat × Nat × List Nat)}
    (eq : N = R*P+(rows.map (fun (h,j,xs) => innerPieces C h j xs)).sum) :
    N = R*P+(rows.map (fun (h,j,_) => j*C*h)).sum +
    (rows.map (fun (h,_,xs) => (xs.map (· * h)).sum)).sum := by
  rw [nestedSum] at eq
  omega

def fits : List Nat → List Nat → Prop
  | [], [] => True
  | c::cs,b::bs => c ≤ b ∧ fits cs bs
  | _,_ => False

theorem allocate {target : Nat} {bs : List Nat} (hb : target ≤ bs.sum) :
    ∃ cs : List Nat, cs.length = bs.length ∧ cs.sum = target ∧
      fits cs bs := by
  induction bs generalizing target with
  | nil =>
    have h : target = 0 := by simpa using hb
    exact ⟨[], by simp [h, fits]⟩
  | cons b bs ih =>
    obtain ⟨cs,l,s,p⟩ := ih (target := target-b) (by
      simp only [List.sum_cons] at hb
      omega)
    refine ⟨min b target :: cs, by simp [l], ?_, by exact ⟨by omega,p⟩⟩
    simp only [List.sum_cons, s]
    omega

theorem cutOutputs {tops cs bs : List Nat}
    (ok : fits cs bs) (room : fits bs tops) :
    (List.zipWith (· - ·) tops cs).sum + cs.sum = tops.sum := by
  induction cs generalizing bs tops with
  | nil =>
    cases bs <;> cases tops <;> simp_all [fits]
  | cons c cs ih =>
    cases bs with
    | nil => simp [fits] at ok
    | cons b bs =>
      cases tops with
      | nil => simp [fits] at room
      | cons t ts =>
        have hc : c ≤ b ∧ fits cs bs := ok
        have ht : b ≤ t ∧ fits bs ts := room
        have rem := ih hc.2 ht.2
        simp only [List.zipWith_cons_cons, List.sum_cons]
        omega

theorem exactAssembly {tops bs : List Nat} (room : fits bs tops)
    (hg : g ≤ tops.sum) (cap : tops.sum-g ≤ bs.sum) :
    ∃ cs, fits cs bs ∧ (List.zipWith (· - ·) tops cs).sum = g := by
  obtain ⟨cs,_,s,ok⟩ := allocate cap
  have tot := cutOutputs ok room
  exact ⟨cs,ok,by omega⟩

end Nested

#print axioms Nested.ceilDiv
#print axioms Nested.ceilSpec
#print axioms Nested.scale
#print axioms Nested.weighted
#print axioms Nested.bounds
#print axioms Nested.sumBound
#print axioms Nested.inner
#print axioms Nested.outer
#print axioms Nested.innerPieces
#print axioms Nested.cleared
#print axioms Nested.nestedSum
#print axioms Nested.roundingRoom
#print axioms Nested.outerNumerator
#print axioms Nested.fits
#print axioms Nested.allocate
#print axioms Nested.cutOutputs
#print axioms Nested.exactAssembly
