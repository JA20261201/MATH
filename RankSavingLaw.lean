import Std

/- Rank-Saving-Law.md, sections 4-6. Lean 4.37.1 + Std. -/
namespace RankSaving

def weight : List Rat → Rat → Rat
  | [], _ => 1
  | a :: xs, b => (if b = a then 1 else 1 / (b-a)) * weight xs b

def total (xs : List Rat) (f : Rat → Rat) := (xs.map f).sum

def mom (xs : List Rat) (n : Nat) := total xs (fun x => weight xs x * x^n)

theorem linear (xs : List Rat) (f g : Rat → Rat) (a : Rat) :
    total xs (fun x => f x - a*g x) = total xs f - a*total xs g := by
  unfold total
  induction xs with
  | nil => simp; grind
  | cons b xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem step (a : Rat) (xs : List Rat) (h : a ∉ xs) (n : Nat) :
    mom (a::xs) (n+1) - a*mom (a::xs) n = mom xs n := by
  unfold mom
  rw [← linear]
  unfold total
  simp only [List.map_cons, List.sum_cons, Rat.pow_succ]
  have e := List.map_congr_left (l:=xs)
    (f:=fun x => weight (a::xs) x * (x^n * x) - a * (weight (a::xs) x * x^n))
    (g:=fun x => weight xs x * x^n) (by
      intro x hx
      have ne : x ≠ a := by grind
      simp only [weight,ite_eq_right ne]
      grind)
  rw [e]
  grind

theorem swap (a b : Rat) (xs : List Rat) (n : Nat) :
    mom (a::b::xs) n = mom (b::a::xs) n := by
  have w : weight (a::b::xs) = weight (b::a::xs) := by
    funext x
    simp only [weight]
    grind
  unfold mom total
  rw [w]
  simp only [List.map_cons,List.sum_cons]
  grind

theorem moments (n : Nat) (xs : List Rat) (h : xs.Nodup)
    (len : xs.length = n+1) :
    (∀ k, k < n → mom xs k = 0) ∧ mom xs n = 1 := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [a] => simp [mom, total, weight]; grind
    | [] | _::_::_ => simp at len
  | succ n ih =>
    match xs with
    | [] | [_] => simp at len
    | a::b::ys =>
      simp only [List.nodup_cons,List.mem_cons] at h
      simp only [List.length_cons] at len
      have h₁ : (b::ys).Nodup := by simp [h]
      have h₂ : (a::ys).Nodup := by simp [h]; grind
      have ha : a ∉ b::ys := by simp; grind
      have hb : b ∉ a::ys := by simp; grind
      have ia := ih (b::ys) h₁ (by simp; omega)
      have ib := ih (a::ys) h₂ (by simp; omega)
      have eq : mom (b::ys) 0 = mom (a::ys) 0 := by
        by_cases hn : n = 0
        · subst n; exact ia.2.trans ib.2.symm
        exact (ia.1 0 (by omega)).trans (ib.1 0 (by omega)).symm
      have base : mom (a::b::ys) 0 = 0 := by
        have e := step b (a::ys) hb 0
        rw [← swap a b ys (0+1), ← swap a b ys 0] at e
        have d := step a (b::ys) ha 0
        have ne : a ≠ b := by grind
        grind
      have low : ∀ k, k < n+1 → mom (a::b::ys) k = 0 := by
        intro k hk
        induction k with
        | zero => exact base
        | succ k ik =>
          have d := step a (b::ys) ha k
          rw [ik (by omega),ia.1 k (by omega)] at d
          grind
      refine ⟨low, ?_⟩
      have d := step a (b::ys) ha n
      rw [low n (by omega),ia.2] at d
      grind

def geom (b t : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => b^(n+1) + t*geom b t n

theorem telescope (b t : Rat) (n : Nat) :
    (t-b)*geom b t n = t^(n+1)-b^(n+1) := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Rat.pow_succ t (n+1), Rat.pow_succ b (n+1)]
    grind

theorem addTotal (xs : List Rat) (f g : Rat → Rat) (a : Rat) :
    total xs (fun x => f x + a*g x) = total xs f + a*total xs g := by
  unfold total
  induction xs with
  | nil => simp; grind
  | cons b xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem evalGeom (xs : List Rat) (t : Rat) (n : Nat)
    (low : ∀ k, k < n → mom xs k = 0) :
    total xs (fun b => weight xs b * geom b t n) = mom xs n := by
  induction n with
  | zero => simp [geom,mom]
  | succ n ih =>
    have u := ih (by intro k hk; exact low k (by omega))
    have e : (fun b => weight xs b * geom b t (n+1)) =
        (fun b => weight xs b * b^(n+1) + t*(weight xs b * geom b t n)) := by
      funext b; rw [geom]; grind
    rw [e,addTotal, u,low n (by omega)]
    unfold mom; grind

structure Axes where
  x : Rat
  y : Rat
  z : Rat

def piece (b w t : Rat) (n : Nat) (v j : Axes) :=
  ((t-b)*v.x+j.x)*((t-b)*v.y+j.y)*(v.z+w*geom b t (n+2)*j.z)

def c0 (b w : Rat) (n : Nat) (v j : Axes) :=
  (j.x-b*v.x)*(j.y-b*v.y)*(v.z+w*b^(n+2)*j.z)

def c1 (b w : Rat) (n : Nat) (v j : Axes) :=
  (j.x*v.y+v.x*j.y-2*b*v.x*v.y)*v.z +
  w*j.z*(j.x*j.y*b^(n+1)-v.x*v.y*b^(n+3))

def hi (b w t : Rat) (v j : Axes) :=
  w*j.z*(v.x*v.y*(t-b)+j.x*v.y+v.x*j.y)

def cube (v : Axes) := v.x*v.y*v.z

theorem oneTerm (b w t : Rat) (n : Nat) (v j : Axes) :
    piece b w t n v j =
    c0 b w n v j + t*c1 b w n v j + t^2*cube v +
    t^(n+3)*hi b w t v j + (t^2*cube j)*(w*geom b t n) := by
  unfold piece c0 c1 cube hi
  have e := telescope b t (n+2)
  have d : geom b t (n+2) = b^(n+2)+t*(b^(n+1)+t*geom b t n) := by
    rfl
  have p : b^(n+3) = b^(n+2)*b := Rat.pow_succ _ _
  have u : (t-b)*geom b t (n+2) = t^(n+3)-b^(n+2)*b := by rw [e,p]
  clear e p
  grind (ringSteps := 1000000)

/-- Section 4: n+1 distinct rational nodes, arbitrary coordinates and parameter. -/
theorem rankSaving (xs : List Rat) (t : Rat) (n : Nat) (j : Axes) (v : Rat → Axes)
    (h : xs.Nodup) (len : xs.length = n+1) :
    total xs (fun b => piece b (weight xs b) t n (v b) j) =
    total xs (fun b => c0 b (weight xs b) n (v b) j) +
    t*total xs (fun b => c1 b (weight xs b) n (v b) j) +
    t^2*(cube j + total xs (fun b => cube (v b))) +
    t^(n+3)*total xs (fun b => hi b (weight xs b) t (v b) j) := by
  have mm := moments n xs h len
  simp only [oneTerm]
  rw [addTotal,addTotal,addTotal,addTotal,evalGeom xs t n mm.1,mm.2]
  grind

/-- Once the coefficients are integral, give both divisibilities without bounds on t. -/
theorem grid (Q t c l₀ l₁ a h : Int) (r : Nat)
    (lo : t^2 ∣ Q*c) (big : Q ∣ t^r) :
    let u := c*(l₀ + t*l₁ + t^2*a + t^(r+2)*h)
    t^2 ∣ Q*u ∧ Q*t^2 ∣ u - c*(l₀+t*l₁) - t^2*c*a := by
  obtain ⟨x,hx⟩ := lo
  obtain ⟨y,hy⟩ := big
  dsimp
  constructor
  · exact ⟨x*(l₀+t*l₁+t^2*a+t^(r+2)*h), by grind⟩
  · refine ⟨c*y*h, ?_⟩
    rw [Int.pow_add,hy]
    grind

#print axioms rankSaving
#print axioms grid

-- A homogeneous polynomial for the obstruction. Its leading coefficient is one.
def obstruction (x d : Int) := x^6*d^4 - 20*x^4*d^6 + 19*x^2*d^8

theorem modPow (x m : Int) (n : Nat) : (x%m)^n%m = x^n%m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ,Int.pow_succ x, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

theorem modOb (x d m : Int) :
    obstruction (x%m) (d%m) % m = obstruction x d % m := by
  unfold obstruction
  rw [Int.add_emod,Int.add_emod _ (19*x^2*d^8),
    Int.sub_emod,Int.sub_emod _ (20*x^4*d^6)]
  simp only [Int.mul_emod,modPow,Int.emod_emod]

set_option maxRecDepth 4096 in
theorem div45 (x d : Int) : 45 ∣ obstruction x d := by
  have h9 : ∀ i j : Fin 9, obstruction i.val j.val % 9 = 0 := by decide +kernel
  have h5 : ∀ i j : Fin 5, obstruction i.val j.val % 5 = 0 := by decide +kernel
  have aux (m : Nat) (hm : 0 < m)
      (h : ∀ i j : Fin m, obstruction i.val j.val % m = 0) :
      obstruction x d % m = 0 := by
    rw [← modOb]
    have lx := Int.emod_lt_of_pos x (by omega : (0:Int) < m)
    have ld := Int.emod_lt_of_pos d (by omega : (0:Int) < m)
    have e := h ⟨(x%m).toNat,by omega⟩ ⟨(d%m).toNat,by omega⟩
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg x (by omega : (m:Int) ≠ 0)),
      Int.toNat_of_nonneg (Int.emod_nonneg d (by omega : (m:Int) ≠ 0))] at e
    exact e
  have a := aux 9 (by decide) h9
  have b := aux 5 (by decide) h5
  omega

theorem clearTen (a d t w e : Int) (cop : d.gcd a = 1)
    (eq : (a^9*(a-t*d))*w = d^10*e) : d^10 ∣ w := by
  have p : d.natAbs.Coprime a.natAbs := cop
  have q : d.natAbs.Coprime (a-t*d).natAbs := by
    change d.gcd (a-t*d) = 1
    rw [Int.gcd_sub_mul_right_right,cop]
  have dv : d^10 ∣ (a^9*(a-t*d))*w := ⟨e,eq⟩
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_mul,
    Int.natAbs_mul,Int.natAbs_pow] at dv
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow]
  exact (((p.pow_right 9).mul_right q).pow_left 10).dvd_of_dvd_mul_left dv

def poly (x : Rat) := x^6 - 20*x^4 + 19*x^2

theorem oneNode (b : Rat) (t w e : Int)
    (he : (w : Rat)*b^9*(b-t) = e) :
    ∃ k : Int, (w:Rat)*poly b = 45*k := by
  let d : Int := b.den
  let a := b.num
  have dn : d ≠ 0 := by have := b.den_nz; unfold d; omega
  have dd : (d:Rat) ≠ 0 := by
    intro h
    apply dn
    apply Rat.intCast_inj.mp
    simpa using h
  have ad : b*d = (a:Rat) := by
    have r := b.num_divInt_den
    rw [Rat.divInt_eq_div] at r
    change (a:Rat) / d = b at r
    grind
  have ce : (a^9*(a-t*d))*w = d^10*e := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_pow]
    rw [← ad,← he]
    grind
  have cp : d.gcd a = 1 := by
    change (Int.ofNat b.den).natAbs.gcd b.num.natAbs = 1
    exact b.reduced.symm
  obtain ⟨u,hu⟩ := clearTen a d t w e cp ce
  obtain ⟨v,hv⟩ := div45 a d
  refine ⟨u*v,?_⟩
  have ov := congrArg (fun x : Int => (x:Rat)) hv
  simp only [obstruction, Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,
    Rat.intCast_sub, Rat.intCast_ofNat] at ov
  rw [← ad] at ov
  rw [hu,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_mul]
  unfold poly
  grind

theorem evalPoly (xs : List Rat) (h : xs.Nodup) (len : xs.length = 7) :
    total xs (fun b => weight xs b * poly b) = 1 := by
  have mm := moments 6 xs h len
  have eq : (fun b => weight xs b * poly b) =
      fun b => weight xs b * b^6 - 20*(weight xs b * b^4) +
        19*(weight xs b * b^2) := by funext b; unfold poly; grind
  rw [eq,addTotal,linear]
  change mom xs 6 - 20*mom xs 4 + 19*mom xs 2 = 1
  rw [mm.2,mm.1 4 (by decide),mm.1 2 (by decide)]
  grind

theorem sum45 (ys : List Rat) (f : Rat → Rat) (s : Rat)
    (h : ∀ b ∈ ys, ∃ k : Int, s*f b = 45*k) :
    ∃ k : Int, s*total ys f = 45*k := by
  unfold total
  induction ys with
  | nil => exact ⟨0,by simp⟩
  | cons b ys ih =>
    obtain ⟨u,hu⟩ := h b (by simp)
    obtain ⟨v,hv⟩ := ih (by intro a ha; exact h a (by simp [ha]))
    exact ⟨u+v,by rw [Rat.intCast_add,List.map_cons,List.sum_cons]; grind⟩

theorem stripTwo (L : Int) (p : Nat) (h : 45 ∣ 2^p*L) : 45 ∣ L := by
  induction p with
  | zero => simpa using h
  | succ p ih =>
    apply ih
    rw [Int.pow_succ,Int.mul_right_comm] at h
    omega

/-- Section 6. A common dyadic clearing exponent for the two coordinate
conditions suffices. The nodes themselves can have arbitrary denominators. -/
theorem sevenNecessity (xs : List Rat) (h : xs.Nodup) (len : xs.length = 7)
    (L t : Int) (p : Nat)
    (high : ∀ b ∈ xs, ∃ w : Int, ((2^p*L:Int):Rat)*weight xs b = w)
    (low : ∀ b ∈ xs, ∃ e : Int,
      ((2^p*L:Int):Rat)*weight xs b*b^9*(b-t) = e) :
    45 ∣ L := by
  apply stripTwo L p
  have u := sum45 xs (fun b => weight xs b*poly b) ((2^p*L:Int):Rat) (by
    intro b hb
    obtain ⟨w,hw⟩ := high b hb
    obtain ⟨e,he⟩ := low b hb
    rw [hw] at he
    rw [← Rat.mul_assoc,hw]
    exact oneNode b t w e he)
  obtain ⟨k,hk⟩ := u
  rw [evalPoly xs h len,Rat.mul_one] at hk
  refine ⟨k,Rat.intCast_inj.mp ?_⟩
  rw [Rat.intCast_mul 45 k, Rat.intCast_ofNat]
  exact hk

#print axioms sevenNecessity

/-- Recover the two hypotheses directly from the Walsh coordinates
B[f_i,j,j] and E[f_i,f_i,j] in Section 6. D is the Walsh dimension. -/
theorem walshObstruction (xs : List Rat) (h : xs.Nodup) (len : xs.length = 7)
    (L D Q : Int) (m p : Nat)
    (high : ∀ b ∈ xs, ∃ w : Int,
      (2:Rat)^p*L*weight xs b*((2:Rat)^m)^7 = w*(D:Rat)*Q)
    (low : ∀ b ∈ xs, ∃ e : Int,
      (2:Rat)^p*L*weight xs b*b^9*(b-(2:Rat)^m) = e*(D:Rat)*((2:Rat)^m)^2) :
    45 ∣ L := by
  apply sevenNecessity xs h len L (2^m) (p+m*7)
  · intro b hb
    obtain ⟨w,hw⟩ := high b hb
    refine ⟨w*D*Q,?_⟩
    rw [Int.pow_add,Int.pow_mul]
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
    grind
  · intro b hb
    obtain ⟨e,he⟩ := low b hb
    refine ⟨e*D*(2^m)^9,?_⟩
    rw [Int.pow_add,Int.pow_mul]
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
    grind

def centered : List Rat := [-3,-2,-1,0,1,2,3]

theorem centeredWeights :
    ∀ b ∈ centered, ∃ z : Int, (16:Rat)*45*weight centered b = z := by
  intro b hb
  simp [centered] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,by decide +kernel⟩
  · exact ⟨-6,by decide +kernel⟩
  · exact ⟨15,by decide +kernel⟩
  · exact ⟨-20,by decide +kernel⟩
  · exact ⟨15,by decide +kernel⟩
  · exact ⟨-6,by decide +kernel⟩
  · exact ⟨1,by decide +kernel⟩

def admissibleWeights (xs : List Rat) (L t : Int) :=
  ∃ p : Nat, (∀ b ∈ xs, ∃ w : Int, ((2^p*L:Int):Rat)*weight xs b = w) ∧
    (∀ b ∈ xs, ∃ e : Int, ((2^p*L:Int):Rat)*weight xs b*b^9*(b-t) = e)

/-- Exact criterion for existence of nodes satisfying the two dyadic
conditions. This is a local statement about weights, not a CP-rank converse. -/
theorem sevenIff (L t : Int) :
    (∃ xs : List Rat, xs.Nodup ∧ xs.length = 7 ∧ admissibleWeights xs L t) ↔
      45 ∣ L := by
  constructor
  · rintro ⟨xs,h,len,p,a,b⟩
    exact sevenNecessity xs h len L t p a b
  · rintro ⟨k,rfl⟩
    refine ⟨centered,by decide +kernel,rfl,4,?_⟩
    have stepW (b : Rat) (hb : b ∈ centered) :
        ∃ w : Int, ((2^4*(45*k):Int):Rat)*weight centered b = w := by
      obtain ⟨z,hz⟩ := centeredWeights b hb
      refine ⟨z*k,?_⟩
      simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
      grind
    refine ⟨stepW,?_⟩
    intro b hb
    obtain ⟨w,hw⟩ := stepW b hb
    have ib : ∃ a : Int, b = a := by
      refine ⟨b.num,?_⟩
      simp [centered] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    obtain ⟨a,ha⟩ := ib
    refine ⟨w*a^9*(a-t),?_⟩
    rw [hw,ha]
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_sub]

#print axioms walshObstruction
#print axioms sevenIff

-- Direct three-bit Walsh table. BitVec.xor computes in three bits.
abbrev Word := BitVec 3

def char3 (i x : Word) : Int :=
  let z := (i &&& x).toNat
  if z = 0 ∨ z = 3 ∨ z = 5 ∨ z = 6 then 1 else -1

def idx (b : Rat) : Word := BitVec.ofNat 3 (b.num+4).toNat

def coords (x y z : Word) (b : Rat) : Axes :=
  ⟨char3 (idx b) x,char3 (idx b) y,char3 (idx b) z⟩

def ones : Axes := ⟨1,1,1⟩

def term3 (i x y z : Word) := char3 i x * char3 i y * char3 i z

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem walshTable : ∀ x y z : Word,
    1 + (term3 1 x y z + (term3 2 x y z + (term3 3 x y z + (term3 4 x y z +
    (term3 5 x y z + (term3 6 x y z + (term3 7 x y z + 0))))))) =
    8 * (if x ^^^ y = z then 1 else 0) := by decide +kernel

theorem walshSum (x y z : Word) :
    cube ones + total centered (fun b => cube (coords x y z b)) =
      8 * ((if x ^^^ y = z then 1 else 0 : Int):Rat) := by
  have eq := congrArg (fun n : Int => (n:Rat)) (walshTable x y z)
  simp only [term3,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at eq
  change (1:Rat)*1*1 + _ = _
  rw [show (1:Rat)*1*1 = 1 by grind]
  exact eq

def scaled (a : Rat) := ∃ v : Int, 720*a = v

theorem scaledSum (xs : List Rat) (f : Rat → Rat)
    (h : ∀ b ∈ xs, scaled (f b)) : scaled (total xs f) := by
  unfold total
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons b xs ih =>
    obtain ⟨u,hu⟩ := h b (by simp)
    obtain ⟨v,hv⟩ := ih (by intro c hc; exact h c (by simp [hc]))
    exact ⟨u+v,by rw [Rat.intCast_add,List.map_cons,List.sum_cons]; grind⟩

theorem scaledNode (b : Rat) (hb : b ∈ centered) (x y z t : Int) :
    let v : Axes := ⟨x,y,z⟩
    let w := weight centered b
    scaled (c0 b w 6 v ones) ∧ scaled (c1 b w 6 v ones) ∧ scaled (hi b w t v ones) := by
  obtain ⟨a,ha⟩ := centeredWeights b hb
  have e : b = (b.num:Rat) := by
    simp [centered] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  generalize weight centered b = w at ha ⊢
  generalize b.num = d at e
  simp only [c0,c1,hi,ones,e]
  refine ⟨⟨(1-d*x)*(1-d*y)*(720*z+a*d^8),?_⟩,
          ⟨720*(y+x-2*d*x*y)*z+a*(d^7-x*y*d^9),?_⟩,
          ⟨a*(x*y*(t-d)+y+x),?_⟩⟩ <;>
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_sub,
      Rat.intCast_ofNat] <;> grind

def sevenRaw (x y z : Word) (t : Int) :=
  total centered (fun b => piece b (weight centered b) t 6 (coords x y z b) ones)

theorem exactSplit (x y z : Word) :
    ∃ a c : Int, ∀ t : Int, ∃ h : Int,
    720*sevenRaw x y z t =
      ((a + t*c + t^2*5760*(if x ^^^ y = z then 1 else 0) + t^9*h : Int):Rat) := by
  let v := coords x y z
  have node (b : Rat) (hb : b ∈ centered) :=
    scaledNode b hb (char3 (idx b) x) (char3 (idx b) y) (char3 (idx b) z)
  obtain ⟨a,ha⟩ := scaledSum centered (fun b => c0 b (weight centered b) 6 (v b) ones)
    (fun b hb => (node b hb 0).1)
  obtain ⟨c,hc⟩ := scaledSum centered (fun b => c1 b (weight centered b) 6 (v b) ones)
    (fun b hb => (node b hb 0).2.1)
  refine ⟨a,c,?_⟩
  intro t
  obtain ⟨h,hh⟩ := scaledSum centered (fun b => hi b (weight centered b) t (v b) ones)
    (fun b hb => (node b hb t).2.2)
  refine ⟨h,?_⟩
  unfold sevenRaw
  rw [rankSaving centered t 6 ones v (by decide +kernel) rfl,walshSum]
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
  rw [← ha,← hc,← hh]
  grind

def approx (x y z : Word) (t : Int) : Rat :=
  720 * sevenRaw x y z t / (128*(t:Rat)^2)

theorem powDiv {a b : Nat} (h : a ≤ b) : (2:Int)^a ∣ 2^b :=
  ⟨2^(b-a),by rw [← Int.pow_add,Nat.add_sub_of_le h]⟩

theorem budgets (q : Nat) (hq : q ≥ 15) :
    let t := (2:Int)^((q+13)/7)
    128*t^2 ∣ 2^q ∧ 128*2^q ∣ t^7 := by
  dsimp
  rw [show (128:Int) = 2^7 by decide, ← Int.pow_mul, ← Int.pow_mul,
    ← Int.pow_add, ← Int.pow_add]
  exact ⟨powDiv (by omega),powDiv (by omega)⟩

theorem normalizeEntry (u : Rat) (a c t h δ Q : Int)
    (nz : t ≠ 0) (small : 128*t^2 ∣ Q) (big : 128*Q ∣ t^7)
    (eq : 720*u = ((a+t*c+t^2*5760*δ+t^9*h:Int):Rat)) :
    let A : Rat := 720*u / (128*(t:Rat)^2)
    (∃ v : Int, (Q:Rat)*A = (v:Rat)) ∧
    (∃ B : Int, A = 45*(δ:Rat)+Q*(B:Rat)+((a+t*c:Int):Rat)/(128*(t:Rat)^2)) := by
  obtain ⟨s,hs⟩ := small
  obtain ⟨b,hb⟩ := big
  have ht : (t:Rat) ≠ 0 := by
    intro r
    apply nz
    apply Rat.intCast_inj.mp
    simpa using r
  have h₁ : (Q:Rat) = 128*(t:Rat)^2*s := by
    rw [hs,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
  have h₂ : (t:Rat)^7 = 128*(Q:Rat)*b := by
    rw [← Rat.intCast_pow,hb,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_ofNat]
  dsimp
  constructor
  · refine ⟨s*(a+t*c+t^2*5760*δ+t^9*h),?_⟩
    rw [eq,Rat.intCast_mul s]
    clear h₂ hs hb
    rw [h₁]
    generalize ((a+t*c+t^2*5760*δ+t^9*h:Int):Rat) = r
    clear eq h₁ nz
    grind
  · refine ⟨b*h,?_⟩
    rw [eq]
    simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_add,Rat.intCast_ofNat]
    clear h₁ hs hb
    have k : (t:Rat)^9 = (t:Rat)^2*(128*(Q:Rat)*b) := by rw [← h₂]; grind
    rw [k]
    clear h₂ k
    grind (ringSteps := 500000)

/-- All 512 entries at all q ≥ 15. The low numerators are fixed before q. -/
theorem xor45 (x y z : Word) :
    ∃ a c : Int, ∀ q : Nat, q ≥ 15 →
    let t := (2:Int)^((q+13)/7)
    let A := approx x y z t
    (∃ v : Int, (2:Rat)^q*A = v) ∧
    (∃ B : Int, A = 45*((if x ^^^ y = z then 1 else 0 : Int):Rat) +
      (2:Rat)^q*B + ((a+t*c:Int):Rat)/(128*(t:Rat)^2)) := by
  obtain ⟨a,c,h⟩ := exactSplit x y z
  refine ⟨a,c,?_⟩
  intro q hq
  let t := (2:Int)^((q+13)/7)
  obtain ⟨d,hd⟩ := h t
  have u := normalizeEntry _ a c t d _ (2^q) (by unfold t; exact Int.pow_ne_zero (by decide))
    (budgets q hq).1 (budgets q hq).2 hd
  simp only [Rat.intCast_pow,Rat.intCast_ofNat] at u
  exact u

#print axioms xor45

/-- A symmetric rational decomposition with a shared list of at most k labels. -/
def SymmetricCP (T : Word → Word → Word → Rat) (k : Nat) :=
  ∃ (xs : List Rat) (u v : Rat → Word → Rat), xs.length ≤ k ∧
    ∀ x y z, T x y z = total xs (fun b => u b x * u b y * v b z)

theorem symmOfCP (T : Word → Word → Word → Rat) (k : Nat) (h : SymmetricCP T k)
    (x y z : Word) : T x y z = T y x z := by
  obtain ⟨xs,u,v,_,e⟩ := h
  rw [e x y z,e y x z]
  congr 1
  funext b
  grind

theorem rescale (s : Rat) (xs : List Rat) (f : Rat → Rat) :
    s * total xs f = total xs (fun b => s*f b) := by
  unfold total
  induction xs with
  | nil => simp
  | cons b xs ih => simp only [List.map_cons,List.sum_cons]; grind

theorem sevenProducts (t : Int) :
    SymmetricCP (fun x y z => approx x y z t) 7 := by
  let s : Rat := 720/(128*(t:Rat)^2)
  refine ⟨centered,fun b x => ((t:Rat)-b)*char3 (idx b) x + 1,
    fun b z => s*((char3 (idx b) z:Rat)+weight centered b*geom b t 8),
    by decide,?_⟩
  intro x y z
  have r : approx x y z t = s * sevenRaw x y z t := by
    unfold approx s
    rw [Rat.div_def,Rat.div_def]
    grind
  dsimp only
  rw [r]
  unfold sevenRaw
  rw [rescale]
  congr 1
  funext b
  simp only [piece,ones,coords]
  grind

theorem symmetric (x y z : Word) (t : Int) :
    approx x y z t = approx y x z t :=
  symmOfCP _ _ (sevenProducts t) x y z

#print axioms sevenProducts
#print axioms symmetric
end RankSaving
