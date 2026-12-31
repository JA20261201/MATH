import Std

/-!
Proof certificates for the long-chain, one-unit torsion estimate.
Self-contained over Lean 4.37.1 and Std.  All coordinates are integers.
-/
namespace LongChain
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (n : Nat) := Fin n → Vec n
variable {n : Nat}

def sum (f : Vec n) : Int := ((List.finRange n).map f).sum
def dot (x y : Vec n) := sum fun i => x i * y i
def sq (x : Vec n) := dot x x
def mv (A : Mat n) (x : Vec n) : Vec n := fun i => dot (A i) x
def tr (A : Mat n) : Mat n := fun i j => A j i
def energy (A : Mat n) := sum fun i => sq (A i)
def unit (i : Fin n) : Vec n := fun j => if j = i then 1 else 0
def zero (n : Nat) : Vec n := fun _ => 0
def lin (a : Int) (x : Vec n) (b : Int) (y : Vec n) : Vec n :=
  fun i => a*x i + b*y i

private theorem nonneg (x : Int) : 0 ≤ x*x := by
  simpa [Int.pow_succ] using Int.sq_nonneg x

private theorem nonnegSum (f : Vec n) (h : ∀ i, 0 ≤ f i) (l : List (Fin n)) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons]; exact Int.add_nonneg (h i) ih

theorem sumNN (f : Vec n) (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f := nonnegSum f h _

private theorem singleLe (f : Vec n) (h : ∀ i, 0 ≤ f i)
    (l : List (Fin n)) {i : Fin n} (hi : i ∈ l) : f i ≤ (l.map f).sum := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | hi
    · have := nonnegSum f h l
      omega
    · have := h j
      have := ih hi
      omega

theorem termLe (f : Vec n) (h : ∀ i, 0 ≤ f i) (i : Fin n) :
    f i ≤ sum f := singleLe f h _ (List.mem_finRange i)

theorem sumLin (a : Int) (f : Vec n) (b : Int) (g : Vec n) :
    sum (fun i => a*f i + b*g i) = a*sum f + b*sum g := by
  unfold sum
  induction List.finRange n with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem sumAdd (f g : Vec n) :
    sum (fun i => f i + g i) = sum f + sum g := by
  simpa using sumLin 1 f 1 g

theorem sumScale (a : Int) (f : Vec n) :
    sum (fun i => a*f i) = a*sum f := by
  simpa using sumLin a f 0 f

theorem sumExch (f : Mat n) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j)) := by
  suffices e : ∀ l : List (Fin n), (l.map (fun i => sum (f i))).sum =
      sum (fun j => (l.map (fun i => f i j)).sum) from e _
  intro l
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    simpa using (sumScale 0 (zero n)).symm
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sumAdd (f i) _).symm

theorem dotComm (x y : Vec n) : dot x y = dot y x := by
  unfold dot
  congr 1
  funext i
  exact Int.mul_comm _ _

theorem dotL (a : Int) (x : Vec n) (b : Int) (y z : Vec n) :
    dot (lin a x b y) z = a*dot x z + b*dot y z := by
  unfold dot lin
  rw [← sumLin]
  congr 1
  funext i
  grind

theorem dotR (x : Vec n) (a : Int) (y : Vec n) (b : Int) (z : Vec n) :
    dot x (lin a y b z) = a*dot x y + b*dot x z := by
  rw [dotComm, dotL, dotComm y x, dotComm z x]

theorem dotZero (x : Vec n) : dot x (zero n) = 0 := by
  simpa [dot,zero] using sumScale 0 x

theorem sqNN (x : Vec n) : 0 ≤ sq x := sumNN _ (fun i => nonneg (x i))

theorem sqEqZero (x : Vec n) (h : sq x = 0) : x = zero n := by
  funext i
  have he := termLe (fun j => x j * x j) (fun j => nonneg _) i
  change x i * x i ≤ sq x at he
  have hn := nonneg (x i)
  have hz : x i * x i = 0 := by omega
  exact (Int.mul_eq_zero.mp hz).elim id id

theorem sqPos {x : Vec n} (h : x ≠ zero n) : 0 < sq x := by
  have h0 := sqNN x
  have : sq x ≠ 0 := fun h1 => h (sqEqZero _ h1)
  omega

private theorem unitSum (f : Vec n) (i : Fin n) (l : List (Fin n))
    (h : l.Nodup) : (l.map (fun j => f j * unit i j)).sum =
      if i ∈ l then f i else 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.sum_cons, ih h.2, List.mem_cons]
    unfold unit
    by_cases he : i = j
    · subst j
      simp [h.1]
    · simp [he, Ne.symm he]

theorem dotUnit (x : Vec n) (i : Fin n) : dot x (unit i) = x i := by
  unfold dot sum
  rw [unitSum _ _ _ (List.nodup_finRange n)]
  simp

theorem mvLin (A : Mat n) (a : Int) (x : Vec n) (b : Int) (y : Vec n) :
    mv A (lin a x b y) = lin a (mv A x) b (mv A y) := by
  funext i
  exact dotR _ _ _ _ _

theorem mvZero (A : Mat n) : mv A (zero n) = zero n := by
  funext i
  exact dotZero _

theorem pairTr (A : Mat n) (x y : Vec n) : dot x (mv A y) = dot (mv (tr A) x) y := by
  unfold dot mv tr
  unfold dot
  simp only [← sumScale]
  rw [sumExch]
  congr 1
  funext j
  rw [Int.mul_comm, ← sumScale]
  congr 1
  funext i
  grind



theorem sqLin (a : Int) (x : Vec n) (b : Int) (y : Vec n) :
    sq (lin a x b y) = a*a*sq x + 2*a*b*dot x y + b*b*sq y := by
  unfold sq
  rw [dotL, dotR, dotR, dotComm y x]
  grind

theorem cauchy (x y : Vec n) : dot x y * dot x y ≤ sq x * sq y := by
  by_cases hy : y = zero n
  · subst y
    simp [sq, dotZero]
  have hn := sqNN (lin (sq y) x (-(dot x y)) y)
  rw [sqLin] at hn
  apply Int.le_of_mul_le_mul_left _ (sqPos hy)
  grind

theorem normBound (A : Mat n) (x : Vec n) :
    sq (mv A x) ≤ energy A * sq x := by
  have h := sumNN (fun i => sq x * sq (A i) + (-1)*(dot (A i) x * dot (A i) x))
    (by intro i; have := cauchy (A i) x; rw [Int.mul_comm (sq x)]; omega)
  rw [sumLin] at h
  change 0 ≤ sq x * energy A + (-1) * sq (mv A x) at h
  rw [Int.mul_comm (energy A)]
  omega

def right (A : Mat n) (d : Int) (v : Vec n) : Prop := ∀ i, mv A v i = -d*v i
def reduce (A : Mat n) (d : Int) (v : Vec n) : Mat n :=
  fun i => lin (sq v) (A i) (d*v i) v

theorem reducedEnergy {A : Mat n} {d : Int} {v : Vec n}
    (hr : right A d v) (hf : energy A = d*d + 1) :
    energy (reduce A d v) = sq v * sq v := by
  have hrow (i : Fin n) :
      sq (reduce A d v i) = (sq v * sq v)*sq (A i) + (-(d*d*sq v))*(v i * v i) := by
    unfold reduce
    rw [sqLin]
    have e : dot (A i) v = -d*v i := hr i
    rw [e]
    grind
  unfold energy
  simp only [hrow]
  rw [sumLin]
  change (sq v * sq v) * energy A + (-(d*d*sq v))*sq v = _
  rw [hf]
  grind

theorem reducedApply (A : Mat n) (d : Int) (v x : Vec n) :
    mv (reduce A d v) x = lin (sq v) (mv A x) (d*dot v x) v := by
  funext i
  change dot (lin _ _ _ _) x = _
  rw [dotL]
  unfold lin mv
  grind

theorem orthogonalContract {A : Mat n} {d : Int} {v : Vec n}
    (hr : right A d v) (hf : energy A = d*d + 1)
    (hv : v ≠ zero n) (z : Vec n) (hz : dot v z = 0) :
    sq (mv A z) ≤ sq z := by
  have h := normBound (reduce A d v) z
  rw [reducedEnergy hr hf, reducedApply, hz, sqLin] at h
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (sqPos hv) (sqPos hv))
  simpa using h

structure Chain (A : Mat n) where
  a : Vec n
  b : Vec n
  c : Vec n
  e : Vec n
  ha : mv A a = b
  hb : mv A b = c
  hc : mv A c = e
  he : mv A e = zero n
  nz : e ≠ zero n

theorem pairIndep {A : Mat n} (J : Chain A) (a b : Int)
    (h : lin a J.c b J.e = zero n) : a = 0 ∧ b = 0 := by
  have h' := congrArg (mv A) h
  rw [mvLin, J.hc, J.he, mvZero] at h'
  have z1 := congrArg (dot J.e) h'
  rw [dotR, dotZero] at z1
  have hp : dot J.e J.e ≠ 0 := by change sq J.e ≠ 0; have := sqPos J.nz; omega
  have ha : a = 0 := (Int.mul_eq_zero.mp (show a * dot J.e J.e = 0 by omega)).resolve_right hp
  have z2 := congrArg (dot J.e) h
  rw [dotR, ha, dotZero] at z2
  exact ⟨ha, (Int.mul_eq_zero.mp (show b * dot J.e J.e = 0 by omega)).resolve_right hp⟩



theorem energyZero {A : Mat n} (he : energy A ≤ 0) (i : Fin n) :
    A i = zero n := by
  have h := termLe (fun j => sq (A j)) (fun _ => sqNN _) i
  change sq (A i) ≤ energy A at h
  have h0 := sqNN (A i)
  exact sqEqZero _ (by omega)

theorem singleColumn {D : Mat n} {j i : Fin n}
    (h : energy D ≤ D j i * D j i)
    (x : Vec n) (hx : x i = 0) : mv D x = zero n := by
  let B : Mat n := fun k => lin 1 (D k) (-(D k i)) (unit i)
  have hu : sq (unit i) = 1 := by rw [sq, dotUnit]; simp [unit]
  have hk (k : Fin n) : sq (B k) = 1*sq (D k) + (-1)*(D k i * D k i) := by
    unfold B
    rw [sqLin, hu, dotUnit]
    grind
  have hB : energy B ≤ 0 := by
    unfold energy
    simp only [hk]
    rw [sumLin]
    have hb := termLe (fun k => D k i * D k i) (fun _ => nonneg _) j
    unfold energy at h
    omega
  funext k
  have g := congrArg (fun u => dot u x) (energyZero hB k)
  change dot (lin 1 (D k) (-(D k i)) (unit i)) x = dot (zero n) x at g
  rw [dotL, dotComm (unit i), dotUnit, hx, dotComm (zero n), dotZero] at g
  change dot (D k) x = 0
  omega

theorem chainAvoidsEigen {A : Mat n} {d : Int} {v : Vec n}
    (J : Chain A) (hr : right A d v) (hd : 2 ≤ d) (hv : v ≠ zero n)
    (a b t : Int) (h : lin a J.c b J.e = lin t v 0 (zero n)) : a = 0 ∧ b = 0 := by
  have e : mv A v = lin (-d) v 0 (zero n) := by
    funext i
    simp [lin,hr i]
  have h' := congrArg (fun x => mv A (mv A x)) h
  change mv A (mv A (lin a J.c b J.e)) = mv A (mv A (lin t v 0 (zero n))) at h'
  rw [mvLin, J.hc, J.he, mvLin, J.he, mvZero, mvLin, e, mvZero, mvLin,
    mvLin, e, mvZero] at h'
  have ht := congrArg (dot v) h'
  simp only [dotR, dotZero, Int.mul_zero, Int.add_zero] at ht
  have hdd : -d ≠ 0 := by omega
  have hvv : dot v v ≠ 0 := by change sq v ≠ 0; have := sqPos hv; omega
  have ht0 : t = 0 := (Int.mul_eq_zero.mp ht.symm).resolve_right
    (Int.mul_ne_zero hdd (Int.mul_ne_zero hdd hvv))
  apply pairIndep J
  rw [h, ht0]
  funext i
  simp [lin,zero]

theorem nonzeroSupport {A : Mat n} {d : Int} {v : Vec n}
    (J : Chain A) (hr : right A d v) (hd : 2 ≤ d) (hv : v ≠ zero n)
    (hf : energy A = d*d + 1)
    (i j : Fin n) (hij : A j i ≠ 0) : v i ≠ 0 := by
  intro hi
  let D := reduce A d v
  have h : energy D ≤ D j i * D j i := by
    have h1 : 1 ≤ A j i * A j i := by
      have := Int.mul_ne_zero hij hij
      have := nonneg (A j i)
      omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (nonneg (sq v))
    have e : D j i = sq v * A j i := by simp [D,reduce,lin,hi]
    rw [e, show energy D = _ from reducedEnergy hr hf]
    grind
  have elim (a b : Int) (he : a*J.b i + b*J.c i = 0) : a = 0 ∧ b = 0 := by
    let x := lin a J.b b J.c
    have hz : mv (reduce A d v) x = zero n := singleColumn h x he
    rw [reducedApply] at hz
    have e : mv A x = lin a J.c b J.e := by rw [show x = _ from rfl, mvLin, J.hb, J.hc]
    rw [e] at hz
    have ha := chainAvoidsEigen J hr hd hv (sq v*a) (sq v*b) (-(d*dot v x))
      (by
        funext k
        have hk := congrFun hz k
        unfold lin zero at *
        grind)
    have hp : sq v ≠ 0 := by have := sqPos hv; omega
    exact ⟨(Int.mul_eq_zero.mp ha.1).resolve_left hp, (Int.mul_eq_zero.mp ha.2).resolve_left hp⟩
  have hh := elim (J.c i) (-(J.b i)) (by grind)
  have hc := (elim 0 1 (by rw [hh.1]; omega)).2
  omega



def skew (A : Mat n) (i j : Fin n) : Prop :=
  ∀ x y : Vec n, dot x (mv A y) - dot (mv A x) y = x i*y j - x j*y i

def form (k : Int) (f x y : Vec n) := k * dot x y - dot f x * dot f y

theorem chainForm {A : Mat n} (J : Chain A) (k : Int) (f : Vec n)
    (hs : ∀ x y, form k f x (mv A y) = form k f (mv A x) y) : k = 0 := by
  have h1 : form k f J.c J.c = 0 := by
    rw [← J.hb, ← hs, ← J.ha, ← hs, J.ha, J.hb, J.hc, J.he]
    simp [form,dotZero]
  have h2 : form k f J.c J.e = 0 := by
    rw [← J.hb, ← hs, J.he]
    simp [form,dotZero]
  have h3 : form k f J.e J.e = 0 := by
    rw [← J.hc, ← hs, J.hc, J.he]
    simp [form,dotZero]
  unfold form at h1 h2 h3
  by_cases hk : k = 0
  · exact hk
  let z := lin (dot f J.e) J.c (-(dot f J.c)) J.e
  have hh : k * sq z = 0 := by
    unfold z
    rw [sqLin]
    unfold sq
    grind
  have hz := sqEqZero z ((Int.mul_eq_zero.mp hh).resolve_left hk)
  have hzero := (pairIndep J _ _ hz).1
  rw [hzero] at h3
  have hp : dot J.e J.e ≠ 0 := by change sq J.e ≠ 0; have := sqPos J.nz; omega
  exact (Int.mul_eq_zero.mp (show k*dot J.e J.e = 0 by omega)).resolve_right hp

theorem noPlane {A : Mat n} {i j : Fin n} {d : Int}
    (J : Chain A) (J' : Chain (tr A)) (hs : skew A i j) (hij : i ≠ j)
    (f : Vec n) (a b r s : Int)
    (hf : ∀ x, dot f x = a*x i + b*x j)
    (hg : ∀ x, dot f (mv A x) + d*dot f x = r*x i + s*x j) :
    a = 0 ∧ b = 0 := by
  have ht (x : Vec n) : dot f (mv (tr A) x) + d * dot f x =
      (r+b)*x i + (s-a)*x j := by
    have he := hs f x
    have hi := hf (unit i)
    have hj := hf (unit j)
    rw [dotUnit] at hi hj
    simp [unit, hij, Ne.symm hij] at hi hj
    rw [pairTr, show tr (tr A) = A from rfl]
    rw [hi,hj] at he
    have := hg x
    grind
  have h1 : a*s-b*r = 0 := by
    apply chainForm J _ f
    intro x y
    have e := hs x y
    have e1 := hg x
    have e2 := hg y
    unfold form
    rw [hf x, hf y]
    rw [hf x] at e1
    rw [hf y] at e2
    grind
  have h2 : -(a*(s-a)-b*(r+b)) = 0 := by
    apply chainForm J' _ f
    intro x y
    have e := hs x y
    have e1 := ht x
    have e2 := ht y
    unfold form
    rw [hf x, hf y, pairTr, show tr (tr A) = A from rfl, ← pairTr A]
    rw [hf x] at e1
    rw [hf y] at e2
    grind
  have ha := nonneg a
  have hb := nonneg b
  have h : a*a+b*b = 0 := by grind
  have a0 := Int.mul_eq_zero.mp (show a*a=0 by omega)
  have b0 := Int.mul_eq_zero.mp (show b*b=0 by omega)
  omega



theorem rightPair {A : Mat n} {v : Vec n} {d : Int} (hr : right A d v)
    (x : Vec n) : dot (mv A v) x = -d * dot v x := by
  have e : mv A v = lin (-d) v 0 (zero n) := by
    funext i
    simp [lin,hr i]
  rw [e,dotL]
  simp

def outside (i j k : Fin n) := k ≠ i ∧ k ≠ j

theorem tailInjective {A : Mat n} {i j : Fin n} {d : Int} {v w : Vec n}
    (J : Chain A) (J' : Chain (tr A)) (hs : skew A i j) (hij : i ≠ j)
    (hr : right A d v) (hl : right (tr A) d w)
    (a b : Int) (h : ∀ k, outside i j k → a*v k + b*w k = 0) :
    lin a v b w = zero n := by
  let f := lin a v b w
  have hrep : f = lin (f i) (unit i) (f j) (unit j) := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [lin,unit,hij]
    by_cases hj : k = j
    · subst k
      simp [lin,unit,Ne.symm hij]
    have h0 : f k = 0 := h k ⟨hi,hj⟩
    simp [h0,lin,unit,hi,hj]
  have hf (x : Vec n) : dot f x = f i*x i + f j*x j := by
    conv => lhs; rw [hrep]
    rw [dotL, dotComm (unit i), dotComm (unit j), dotUnit, dotUnit]
  have hg (x : Vec n) : dot f (mv A x) + d * dot f x =
      (-(a*v j))*x i + (a*v i)*x j := by
    have h1 := hs v x
    rw [rightPair hr] at h1
    have h2 : dot w (mv A x) = -d*dot w x := by rw [pairTr, rightPair hl]
    unfold f
    rw [dotL,dotL,h2]
    grind
  have hp := noPlane J J' hs hij f _ _ _ _ hf hg
  change f = _
  rw [hrep, hp.1,hp.2]
  funext k
  simp [lin,zero]

theorem noParallel {A : Mat n} {i j : Fin n} {d : Int} {v : Vec n}
    (J : Chain A) (hs : skew A i j) (hij : i ≠ j)
    (hr : right A d v) (hd : 2 ≤ d) (hv : v ≠ zero n)
    (hf : energy A = d*d + 1)
    (h : ∀ x, dot v (mv A x) = -d*dot v x) : False := by
  have hv1 := hs v (unit i)
  have hv2 := hs v (unit j)
  rw [h, rightPair hr] at hv1 hv2
  have hu := hs (unit i) (unit j)
  rw [dotComm (unit i), dotUnit, dotUnit] at hu
  unfold mv at hu
  rw [dotUnit,dotUnit] at hu
  simp [unit, hij, Ne.symm hij] at hv1 hv2 hu
  by_cases h1 : A i j = 0
  · exact nonzeroSupport J hr hd hv hf i j (by omega) (by omega)
  · exact nonzeroSupport J hr hd hv hf j i h1 (by omega)

theorem tailMinor {A : Mat n} {i j : Fin n} {d : Int} {v w : Vec n}
    (J : Chain A) (J' : Chain (tr A)) (hs : skew A i j) (hij : i ≠ j)
    (hr : right A d v) (hl : right (tr A) d w)
    (hd : 2 ≤ d) (hv : v ≠ zero n) (hw : w ≠ zero n)
    (hf : energy A = d*d + 1) :
    ∃ k l, outside i j k ∧ outside i j l ∧ 1 ≤ v k*w l-v l*w k := by
  have htail : ∃ k, outside i j k ∧ v k ≠ 0 := by
    apply Classical.byContradiction
    intro h
    have h0 := tailInjective J J' hs hij hr hl 1 0
      (by
        intro k hk
        have : v k = 0 := Classical.byContradiction (fun e => h ⟨k,hk,e⟩)
        simp [this])
    exact hv (by funext k; simpa [lin] using congrFun h0 k)
  obtain ⟨k,hk,hvk⟩ := htail
  apply Classical.byContradiction
  intro h
  have hminor := tailInjective J J' hs hij hr hl (w k) (-(v k))
    (by
      intro l hl'
      have p : ¬ 1 ≤ v k*w l-v l*w k := fun e => h ⟨k,l,hk,hl',e⟩
      have q : ¬ 1 ≤ v l*w k-v k*w l := fun e => h ⟨l,k,hl',hk,e⟩
      have e : v k*w l-v l*w k = 0 := by omega
      grind)
  have hrel (x : Vec n) : w k * dot v x = v k * dot w x := by
    have e := congrArg (fun y => dot y x) hminor
    change dot (lin _ _ _ _) x = dot (zero n) x at e
    rw [dotL, dotComm (zero n), dotZero] at e
    grind
  have hwk : w k ≠ 0 := by
    intro e
    have h1 := hrel w
    rw [e] at h1
    have h2 := sqPos hw
    unfold sq at h2
    exact Int.mul_ne_zero hvk (show dot w w ≠ 0 by omega) (by omega)
  apply noParallel J hs hij hr hd hv hf
  intro x
  apply Int.eq_of_mul_eq_mul_left hwk
  rw [hrel, pairTr, rightPair hl]
  have e := hrel x
  grind


end LongChain

#print axioms LongChain.sumNN
#print axioms LongChain.termLe
#print axioms LongChain.sumLin
#print axioms LongChain.sumAdd
#print axioms LongChain.sumScale
#print axioms LongChain.sumExch
#print axioms LongChain.dotComm
#print axioms LongChain.dotL
#print axioms LongChain.dotR
#print axioms LongChain.dotZero
#print axioms LongChain.sqNN
#print axioms LongChain.sqEqZero
#print axioms LongChain.sqPos
#print axioms LongChain.dotUnit
#print axioms LongChain.mvLin
#print axioms LongChain.mvZero
#print axioms LongChain.pairTr
#print axioms LongChain.sqLin
#print axioms LongChain.cauchy
#print axioms LongChain.normBound
#print axioms LongChain.reducedEnergy
#print axioms LongChain.reducedApply
#print axioms LongChain.orthogonalContract
#print axioms LongChain.pairIndep
#print axioms LongChain.energyZero
#print axioms LongChain.singleColumn
#print axioms LongChain.chainAvoidsEigen
#print axioms LongChain.nonzeroSupport
#print axioms LongChain.chainForm
#print axioms LongChain.noPlane
#print axioms LongChain.rightPair
#print axioms LongChain.tailInjective
#print axioms LongChain.noParallel
#print axioms LongChain.tailMinor
