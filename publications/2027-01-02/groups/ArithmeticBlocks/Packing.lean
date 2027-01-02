import Std

/- Positive packing, with common denominator B*P. The CRT and binary
   expansions enter as finite certificates, not a primality theorem.
   A block stores its numerator, maximum output, and excess budget. -/
namespace Packing

def ceilDiv (x y : Nat) := (x+y-1)/y

theorem ceilSpec {x y : Nat} (hy : 0 < y) :
    x ≤ ceilDiv x y * y ∧ ceilDiv x y * y < x+y := by
  have h := Nat.mod_add_div (x+y-1) y
  have h' := Nat.mod_lt (x+y-1) hy
  rw [Nat.mul_comm y] at h
  unfold ceilDiv
  omega

variable {n B P N T g M : Nat}

theorem scale (hn : 1 ≤ n) (hg : 0 < g) (ht : g ≤ T)
    (cb : B = ceilDiv (32*n*T) g) : 32*n ≤ B ∧ B*g ≤ 33*n*T := by
  obtain ⟨lo, hi⟩ := ceilSpec (x := 32*n*T) hg
  rw [←cb] at lo hi
  have hnT : T ≤ n*T := by simpa using Nat.mul_le_mul_right T hn
  exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.mul_le_mul_left (32*n) ht) lo) hg,
    by grind⟩

theorem weighted (hp : T < P) (hb : 0 < B) (ht : 0 < T)
    (cn : N = ceilDiv ((g+M)*B*P) T) :
    (g+M)*(B*P) ≤ N*T ∧ N*T < (g+M+1)*(B*P) := by
  obtain ⟨lo, hi⟩ := ceilSpec (x := (g+M)*B*P) ht
  rw [←cn] at lo hi
  have bp : P ≤ B*P := by simpa using Nat.mul_le_mul_right P hb
  grind

theorem bounds (hn : 1 ≤ n) (hg : 0 < g) (ht : g ≤ T) (hp : T < P)
    (hm : M ≤ g) (cb : B = ceilDiv (32*n*T) g)
    (cn : N = ceilDiv ((g+M)*B*P) T) :
    32*n*P ≤ N ∧ N ≤ 67*n*P := by
  obtain ⟨_,bk⟩ := scale hn hg ht cb
  have ht' := Nat.lt_of_lt_of_le hg ht
  obtain ⟨lo, hi⟩ := ceilSpec (x := (g+M)*B*P) ht'
  rw [←cn] at lo hi
  obtain ⟨bl,_⟩ := ceilSpec (x := 32*n*T) hg
  rw [←cb] at bl
  have bl' := Nat.mul_le_mul_right P bl
  have ml := Nat.mul_le_mul_right P (Nat.mul_le_mul_right B
    (show g ≤ g+M by omega))
  have mu := Nat.mul_le_mul_right P (Nat.mul_le_mul_right B hm)
  have bu := Nat.mul_le_mul_right P bk
  have h1 : T ≤ n*P*T := by
    have hnp := Nat.mul_pos hn (Nat.zero_lt_of_lt hp)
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

theorem plain {xs : List Nat} (hp : 0 < P) (count : xs.length ≤ n)
    (terms : ∀ x ∈ xs, x < P) (lo : 32*n*P ≤ N) (hi : N ≤ 67*n*P)
    (crt : P ∣ N-xs.sum) :
    ∃ A, N = A*P+xs.sum ∧ 31*n ≤ A ∧ A ≤ 67*n := by
  have u := Nat.le_trans (sumBound (xs := xs) (fun x hx => Nat.le_of_lt (terms x hx))) (Nat.mul_le_mul_right P count)
  have e : 32*n*P = 31*n*P+n*P := by grind
  obtain ⟨A,ha⟩ := crt
  rw [Nat.mul_comm] at ha
  refine ⟨A, by omega, Nat.le_of_mul_le_mul_right ?_ hp, Nat.le_of_mul_le_mul_right ?_ hp⟩
  · omega
  · omega



structure Block where
  weight : Nat
  top : Nat
  extra : Nat

def Close (T D : Nat) (x : Block) : Prop :=
  (x.top+2)*D ≤ x.weight*T ∧ x.weight*T ≤ (x.top+4)*D

/- A local block U has denominator B*d, digit b and common scale
   P = d*h. Its numerator in units 1/(B*P) is b*h. -/
def oddTop (T a b : Nat) := 2*((T*b/a-3)/2)+1

theorem topBounds {a b : Nat} (ha : 0 < a) (large : 5*a ≤ T*b) :
    (oddTop T a b+2)*a ≤ T*b ∧ T*b < (oddTop T a b+4)*a := by
  have hl := Nat.div_mul_le_self (T*b) a
  have hh := Nat.mod_add_div (T*b) a
  rw [Nat.mul_comm a] at hh
  have hm := Nat.mod_lt (T*b) ha
  have h : 5 ≤ T*b/a := (Nat.le_div_iff_mul_le ha).mpr large
  have low : oddTop T a b + 2 ≤ T*b/a := by unfold oddTop; omega
  have high : T*b/a+1 ≤ oddTop T a b+4 := by unfold oddTop; omega
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right a low) hl, ?_⟩
  apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right a high)
  rw [Nat.succ_mul]
  omega

def piece (T B d h b : Nat) : Block :=
  ⟨b*h, oddTop T (B*d) b, 8*(B*d)⟩

theorem closePiece {d h b : Nat} (ha : 0 < B*d) (large : 5*(B*d) ≤ T*b) :
    Close T (B*(d*h)) (piece T B d h b) := by
  obtain ⟨l,u⟩ := topBounds ha large
  have l' := Nat.mul_le_mul_right h l
  have u' := Nat.mul_le_mul_right h (Nat.le_of_lt u)
  simp only [Close, piece]
  grind

theorem together {D : Nat} {xs : List Block} (h : ∀ x ∈ xs, Close T D x) :
    ((xs.map Block.top).sum + 2*xs.length)*D ≤ (xs.map Block.weight).sum*T ∧
    (xs.map Block.weight).sum*T ≤ ((xs.map Block.top).sum + 4*xs.length)*D := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l,u⟩ := h x (by simp)
    obtain ⟨ll,uu⟩ := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    grind

theorem cap (hn : 1 ≤ n) {A : Nat} (hl : 31*n ≤ A) (hb : 32*n ≤ B) :
    512*n*n ≤ A*B ∧ 68*n*n*4 ≤ 512*n*n := by
  have h := Nat.mul_le_mul hl hb
  have h' := Nat.mul_pos hn hn
  grind

theorem allocate (A : Nat) {target : Nat} (bound : target ≤ A*B) :
    ∃ cs : List Nat, cs.length = A ∧ (∀ c ∈ cs, c ≤ B) ∧ cs.sum = target := by
  induction A generalizing target with
  | zero =>
    have : target = 0 := by simpa using bound
    exact ⟨[], by simp [this]⟩
  | succ A ih =>
    rw [Nat.succ_mul] at bound
    obtain ⟨cs,len,ok,total⟩ := ih (target := target - B) (by omega)
    refine ⟨min B target :: cs, by simp [len], ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with h | h
      · omega
      · exact ok c h
    · rw [List.sum_cons, total]
      omega

theorem cutOutput {cs : List Nat} {m : Nat} (lim : ∀ c ∈ cs, c ≤ m) :
    (cs.map (fun c => m-c)).sum + cs.sum = cs.length*m := by
  induction cs with
  | nil => simp
  | cons x xs ih =>
    have h := lim x (by simp)
    have k := ih (fun y hy => lim y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem sumCopies (x : Block) (f : Block → Nat) (A : Nat) :
    ((List.replicate A x).map f).sum = A*f x := by
  simp [List.sum_replicate_nat]

theorem rangeTotal {D m u : Nat} (hD : 0 < D)
    (num : (g+M)*D ≤ N*T ∧ N*T < (g+M+1)*D)
    (w : (m+2*u)*D ≤ N*T ∧ N*T ≤ (m+4*u)*D) (lim : 4*u ≤ M) :
    g ≤ m ∧ m ≤ g+M := by
  have h := Nat.le_of_mul_le_mul_right (Nat.le_trans num.1 w.2) hD
  have h' := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt w.1 num.2)
  omega

theorem joint {A : Nat} {u : Block} {xs : List Block} (hp : 0 < P) (hb : 0 < B)
    (num : (g+M)*(B*P) ≤ N*T ∧ N*T < (g+M+1)*(B*P))
    (eqn : N = A*P + (xs.map Block.weight).sum) (uw : u.weight = P)
    (uh : B ≤ u.top) (uc : Close T (B*P) u) (xc : ∀ x ∈ xs, Close T (B*P) x)
    (lim : 4*(A+xs.length) ≤ M) (room : M ≤ A*B) :
    ∃ cs : List Nat, cs.length = A ∧ (∀ c ∈ cs, c ≤ B) ∧
      (cs.map (fun c => u.top-c)).sum + (xs.map Block.top).sum = g := by
  have all : ∀ x ∈ List.replicate A u ++ xs, Close T (B*P) x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (List.mem_replicate.mp hx).2.symm ▸ uc
    · exact xc x hx
  have w := together all
  simp only [List.map_append, List.sum_append, sumCopies, List.length_append,
    List.length_replicate, uw, ← eqn] at w
  obtain ⟨l,h⟩ := rangeTotal (Nat.mul_pos hb hp) num w lim
  obtain ⟨cs,count,bd,cuts⟩ := allocate (B := B) A
    (target := A*u.top + (xs.map Block.top).sum - g) (by omega)
  have out := cutOutput (cs := cs) (fun c hc => Nat.le_trans (bd c hc) uh)
  rw [count] at out
  exact ⟨cs,count,bd,by omega⟩


theorem counts {A J : Nat} (hn : 1 ≤ n) (ha : A ≤ 67*n) (hj : J ≤ n)
    {xs : List Block} (hx : xs.length ≤ n*J) :
    4*(A+xs.length) ≤ 512*n*n := by
  have hnn : n ≤ n*n := by simpa using Nat.mul_le_mul_right n hn
  have h := Nat.mul_le_mul_left n hj
  rw [Nat.mul_assoc]
  omega

theorem budget {A J : Nat} {u : Block} {xs : List Block}
    (ha : A ≤ 67*n) (hx : xs.length ≤ n*J) (hu : u.extra ≤ 8*B)
    (xc : ∀ x ∈ xs, x.extra ≤ 8*(B*n)) :
    A*u.extra + (xs.map Block.extra).sum ≤ 8*B*(67*n + n*n*J) := by
  have h := Nat.mul_le_mul ha hu
  have hh : (xs.map Block.extra).sum ≤ xs.length*(8*(B*n)) := by
    rw [← List.length_map (f := Block.extra) (as := xs)]
    apply sumBound
    intro y hy
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hy
    exact xc x mem
  have hh' := Nat.mul_le_mul_right (8*(B*n)) hx
  grind

theorem rowLengths {rows : List (List Block)} {J : Nat}
    (hm : rows.length ≤ n) (hr : ∀ row ∈ rows, row.length ≤ J) :
    rows.flatten.length ≤ n*J := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right J hm)
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have h := hr row (by simp)
    have h' := ih (by simp at hm;omega) (fun y hy => hr y (by simp [hy]))
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

def numer (row : List Block) := (row.map Block.weight).sum

theorem splitPieces (T B d h : Nat) (digits : List Nat) :
    numer (digits.map (piece T B d h)) = digits.sum*h := by
  induction digits with
  | nil => simp [numer]
  | cons b bs ih =>
    unfold numer at *
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
    rfl

theorem smallRow {d h : Nat} {digits : List Nat}
    (hw : 0 < h) (hx : digits.sum < d) :
    numer (digits.map (piece T B d h)) < d*h := by
  rw [splitPieces]
  exact Nat.mul_lt_mul_of_pos_right hx hw

theorem rowSum (rows : List (List Block)) :
    (rows.map numer).sum = (rows.flatten.map Block.weight).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append, ih, numer]

/- J bounds the number of binary digits. CRT supplies the divisibility
   for the already split rows. Realization of a cut uses the shifted
   block construction and is not assumed to be formalized here. -/
theorem packing {J : Nat} {rows : List (List Block)} {u : Block}
    (hn : 1 ≤ n) (hg : 0 < g) (ht : g ≤ T) (hp : T < P)
    (hm : 512*n*n ≤ g) (cb : B = ceilDiv (32*n*T) g)
    (cn : N = ceilDiv ((g+512*n*n)*B*P) T)
    (mr : rows.length ≤ n) (jr : ∀ row ∈ rows, row.length ≤ J) (hj : J ≤ n)
    (terms : ∀ row ∈ rows, numer row < P)
    (crt : P ∣ N-(rows.map numer).sum)
    (uw : u.weight = P) (uh : B ≤ u.top) (uc : Close T (B*P) u)
    (xc : ∀ x ∈ rows.flatten, Close T (B*P) x) (hu : u.extra ≤ 8*B)
    (hx : ∀ x ∈ rows.flatten, x.extra ≤ 8*(B*n)) :
    ∃ (A : Nat) (cs : List Nat), N = A*P+(rows.flatten.map Block.weight).sum ∧
      31*n ≤ A ∧ A ≤ 67*n ∧ cs.length = A ∧ (∀ c ∈ cs, c ≤ B) ∧
      (cs.map (fun c => u.top-c)).sum + (rows.flatten.map Block.top).sum = g ∧
      A*u.extra + (rows.flatten.map Block.extra).sum ≤ 8*B*(67*n + n*n*J) := by
  obtain ⟨lo,hi⟩ := bounds hn hg ht hp hm cb cn
  have le := (scale hn hg ht cb).1
  have hp' := Nat.zero_lt_of_lt hp
  have hterms : ∀ x ∈ rows.map numer, x < P := by
    intro x hx'
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp hx'
    exact terms row mem
  obtain ⟨A,eqn,la,ua⟩ := plain hp' (by simpa using mr) hterms lo hi crt
  rw [rowSum] at eqn
  have hb : 0 < B := by omega
  have dbl := weighted hp hb (by omega) cn
  have len := rowLengths mr jr
  obtain ⟨cs,cc,bd,out⟩ := joint hp' hb dbl eqn uw uh uc xc
    (counts hn ua hj len) (cap hn la le).1
  exact ⟨A,cs,eqn,la,ua,cc,bd,out,budget ua len hu hx⟩
end Packing

#print axioms Packing.ceilDiv
#print axioms Packing.ceilSpec
#print axioms Packing.scale
#print axioms Packing.weighted
#print axioms Packing.bounds
#print axioms Packing.sumBound
#print axioms Packing.plain
#print axioms Packing.Close
#print axioms Packing.oddTop
#print axioms Packing.topBounds
#print axioms Packing.piece
#print axioms Packing.closePiece
#print axioms Packing.together
#print axioms Packing.cap
#print axioms Packing.allocate
#print axioms Packing.cutOutput
#print axioms Packing.sumCopies
#print axioms Packing.rangeTotal
#print axioms Packing.joint
#print axioms Packing.counts
#print axioms Packing.budget
#print axioms Packing.rowLengths
#print axioms Packing.numer
#print axioms Packing.splitPieces
#print axioms Packing.smallRow
#print axioms Packing.rowSum
#print axioms Packing.packing
