import ChainBase

namespace LongChain
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {n : Nat}

private theorem sqN (x : Int) : 0 ≤ x*x := by simpa [Int.pow_succ] using Int.sq_nonneg x

theorem twoSquares (x : Vec n) (i j : Fin n) (hij : i ≠ j) :
    x i*x i + x j*x j ≤ sq x := by
  let u := lin (x i) (unit i) (x j) (unit j)
  have hu : sq u = x i*x i + x j*x j := by
    unfold u
    rw [sqLin]
    unfold sq
    rw [dotUnit, dotUnit, dotUnit]
    simp [unit,Ne.symm hij]
  have ht : dot x u = x i*x i+x j*x j := by
    unfold u
    rw [dotR,dotUnit,dotUnit]
  have ht' := sqNN (lin 1 x (-1) u)
  rw [sqLin, hu, ht] at ht'
  omega

theorem witness {A : Mat n} {i j k l : Fin n} {d : Int} {v w : Vec n}
    (hs : skew A i j) (hl : right (tr A) d w)
    (hk : outside i j k) (hl' : outside i j l)
    (hkl : 1 ≤ v k*w l-v l*w k) :
    ∃ u, dot v u = 0 ∧ 1 ≤ dot w u ∧ sq u ≤ sq v ∧
      dot u (mv A w) = -d*dot u w := by
  have hne : k ≠ l := by intro h; subst l; omega
  let u := lin (v k) (unit l) (-(v l)) (unit k)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · unfold u
    rw [dotR,dotUnit,dotUnit]
    grind
  · unfold u
    rw [dotR,dotUnit,dotUnit]
    grind
  · unfold u
    rw [sqLin]
    unfold sq
    rw [dotUnit,dotUnit,dotUnit]
    have e := twoSquares v k l hne
    simp [unit,hne]
    unfold sq at e
    grind
  · have hui : u i = 0 := by simp [u,lin,unit,Ne.symm hk.1, Ne.symm hl'.1]
    have huj : u j = 0 := by simp [u,lin,unit,Ne.symm hk.2, Ne.symm hl'.2]
    have h1 := hs u w
    rw [hui,huj,dotComm (mv A u),pairTr A w u,rightPair hl, dotComm w u] at h1
    grind

theorem cost {d : Int} {v w u z b : Vec n}
    (hd : 2 ≤ d) (hz : z ≠ zero n)
    (hw : 0 ≤ dot v w) (hzv : dot v z = 0)
    (hu : dot v u = 0) (hu' : sq u ≤ sq v)
    (hb : sq b ≤ sq z)
    (hub : d * sq v ≤ dot u b)
    (hzb : dot v w * dot v b = d*sq z - dot z b) :
    2*d*(d-1) < dot v w := by
  have hp : 0 < d := by omega
  have hz0 := sqPos hz
  have hz1 : 0 < (d-1)*sq z := Int.mul_pos (by omega) hz0
  have hne : z ≠ b := by
    intro he
    rw [← he] at hzb
    rw [hzv] at hzb
    change dot v w * 0 = d*sq z - sq z at hzb
    grind
  have hdiff : 0 < sq (lin 1 z (-1) b) := by
    apply sqPos
    intro e
    apply hne
    funext i
    have hi := congrFun e i
    simp [lin,zero] at hi
    omega
  rw [sqLin] at hdiff
  have hcost : (d-1)*sq z < dot v w * dot v b := by grind
  have he := sqNN (lin 1 b (-1) (lin d v d u))
  rw [sqLin, sqLin, dotR, dotComm b v, dotComm b u, hu] at he
  have he1 := Int.mul_le_mul_of_nonneg_left hu' (sqN d)
  have he2 := Int.mul_le_mul_of_nonneg_left hub (show 0 ≤ d by omega)
  have hag : 2*d*dot v b ≤ sq z := by grind
  have hz2 := Int.mul_le_mul_of_nonneg_left hag (show 0 ≤ d-1 by omega)
  have hvb : 0 < dot v b := by
    have h0 := Int.lt_trans hz1 hcost
    apply Int.lt_of_mul_lt_mul_left (a:=dot v w) _ hw
    simpa using h0
  apply Int.lt_of_mul_lt_mul_left _ (show 0 ≤ dot v b by omega)
  grind



/-- The integer height bound. It has no restriction on the number of coordinates. -/
theorem height {A : Mat n} {i j : Fin n} {d : Int} {v w : Vec n}
    (J : Chain A) (J' : Chain (tr A)) (hs : skew A i j) (hij : i ≠ j)
    (hr : right A d v) (hl : right (tr A) d w)
    (hd : 2 ≤ d) (hv : v ≠ zero n) (hw : w ≠ zero n)
    (hf : energy A = d*d + 1) (ho : 0 ≤ dot v w) :
    2*d*(d-1) < dot v w := by
  obtain ⟨k,l,hk,hl',hkl⟩ := tailMinor J J' hs hij hr hl hd hv hw hf
  obtain ⟨u,hu,hwu,hu',huw⟩ := witness hs hl hk hl' hkl
  let z := lin (sq v) w (-(dot v w)) v
  let b := lin (-1) (mv A z) 0 (zero n)
  have hzv : dot v z = 0 := by
    unfold z
    rw [dotR]
    unfold sq
    grind
  have hvp := sqPos hv
  have hzu : dot z u = sq v * dot w u := by
    unfold z
    rw [dotL,hu]
    simp
  have hz : z ≠ zero n := by
    intro he
    rw [he, dotComm (zero n), dotZero] at hzu
    have h := Int.mul_pos hvp (show 0 < dot w u by omega)
    omega
  have hb : sq b ≤ sq z := by
    unfold b
    rw [sqLin]
    simpa using orthogonalContract hr hf hv z hzv
  have hub : d*sq v ≤ dot u b := by
    unfold b z
    rw [dotR, mvLin, dotR, huw, dotComm u (mv A v), rightPair hr, hu, dotComm u w]
    have hdv := Int.mul_pos (show 0 < d by omega) hvp
    have he := Int.mul_le_mul_of_nonneg_left hwu (show 0 ≤ d*sq v by omega)
    grind
  have hw1 : dot w b = d*dot w z := by
    unfold b
    rw [dotR,pairTr,rightPair hl]
    grind
  have hz1 : sq z = sq v * dot w z := by
    change dot (lin (sq v) w (-(dot v w)) v) z = _
    rw [dotL,hzv]
    simp
  have hz2 : dot z b = sq v * dot w b + (-(dot v w))*dot v b := dotL _ _ _ _ _
  have hzb : dot v w * dot v b = d*sq z - dot z b := by
    rw [hz1,hz2,hw1]
    grind
  exact cost hd hz ho hzv hu hu' hb hub hzb

theorem torsionFive {A : Mat n} {i j : Fin n} {d T : Int} {v w : Vec n}
    (J : Chain A) (J' : Chain (tr A)) (hs : skew A i j) (hij : i ≠ j)
    (hr : right A d v) (hl : right (tr A) d w)
    (hd : 2 ≤ d) (hv : v ≠ zero n) (hw : w ≠ zero n)
    (hf : energy A = d*d + 1) (ho : 0 ≤ dot v w)
    (ht : 0 < T) (hm : T*dot v w = d^4) :
    2*(d-1)*T < d^3 ∧ T < d^2 ∧ T < d*(d+1) := by
  have hh := height J J' hs hij hr hl hd hv hw hf ho
  have htm := Int.mul_lt_mul_of_pos_left hh ht
  have hp : 0 < d := by omega
  have h1 : 2*(d-1)*T < d^3 := by
    apply Int.lt_of_mul_lt_mul_left _ (show 0 ≤ d by omega)
    grind
  have h2 : T < d^2 := by
    have h := Int.mul_le_mul_of_nonneg_right (show d ≤ 2*(d-1) by omega) (show 0 ≤ T by omega)
    apply Int.lt_of_mul_lt_mul_left _ (show 0 ≤ d by omega)
    grind
  have h3 : T < d*(d+1) := by grind
  exact ⟨h1,h2,h3⟩



def traceSq (A : Mat n) := sum fun i => dot (A i) (tr A i)
def diff (A : Mat n) : Mat n := fun i => lin 1 (A i) (-1) (tr A i)

theorem skewEnergy (A : Mat n) :
    energy (diff A) = 2*(energy A - traceSq A) := by
  have et : energy (tr A) = energy A := by
    unfold energy sq dot tr
    exact sumExch _
  have e (i : Fin n) : sq (diff A i) = 1*sq (A i) +
      (1*sq (tr A i) + (-2)*dot (A i) (tr A i)) := by
    unfold diff
    rw [sqLin]
    grind
  unfold energy
  simp only [e]
  rw [sumAdd, sumLin,sumScale]
  change 1*energy A + (1*energy (tr A) + (-2)*traceSq A) = 2*(energy A-traceSq A)
  rw [et]
  grind

theorem skewOfEnergy {A : Mat n} (h : energy (diff A) = 2) :
    ∃ i j, i ≠ j ∧ skew A i j := by
  let D := diff A
  have han (i j : Fin n) : D i j = -D j i := by
    unfold D diff tr lin
    grind
  have hn : ∃ i j, 0 < D i j := by
    apply Classical.byContradiction
    intro hc
    have hz (i : Fin n) : D i = zero n := by
      funext j
      have h1 : ¬ 0 < D i j := fun e => hc ⟨i,j,e⟩
      have h2 : ¬ 0 < D j i := fun e => hc ⟨j,i,e⟩
      have he := han i j
      change D i j = 0
      omega
    have he0 : energy D = 0 := by
      unfold energy
      simp only [hz,sq,dotZero]
      simpa using sumScale 0 (zero n)
    change energy D = 2 at h
    omega
  obtain ⟨i,j,hij⟩ := hn
  have hne : i ≠ j := by intro e; subst j; have := han i i; omega
  let c := D i j
  let M : Mat n := fun k => lin (unit i k) (unit j) (-(unit j k)) (unit i)
  let B : Mat n := fun k => lin 1 (D k) (-c) (M k)
  have h1 (k : Fin n) : sq (M k) =
      unit i k * unit i k + unit j k * unit j k := by
    unfold M
    rw [sqLin]
    unfold sq
    rw [dotUnit,dotUnit,dotUnit]
    have hij0 : unit j i = 0 := by simp [unit,hne]
    have hii : unit i i = 1 := by simp [unit]
    have hjj : unit j j = 1 := by simp [unit]
    rw [hij0,hii,hjj]
    grind
  have h2 (k : Fin n) : dot (D k) (M k) =
      tr D j k * unit i k + (-1)*(tr D i k * unit j k) := by
    unfold M tr
    rw [dotR,dotUnit,dotUnit]
    grind
  have he : energy M = 2 := by
    unfold energy
    simp only [h1]
    rw [sumAdd]
    change dot (unit i) (unit i) + dot (unit j) (unit j) = 2
    rw [dotUnit,dotUnit]
    simp [unit]
  have hd : sum (fun k => dot (D k) (M k)) = 2*c := by
    simp only [h2]
    rw [sumAdd, sumScale]
    change dot (tr D j) (unit i) + (-1)*dot (tr D i) (unit j) = 2*c
    rw [dotUnit,dotUnit]
    unfold tr c
    have := han i j
    omega
  have hb : energy B = 2 - 2*(c*c) := by
    have hb1 (k : Fin n) : sq (B k) =
        1 * sq (D k) + ((-2*c)*dot (D k) (M k) + (c*c)*sq (M k)) := by
      unfold B
      rw [sqLin]
      grind
    unfold energy
    simp only [hb1]
    rw [sumAdd,sumLin,sumScale,hd]
    change 1*energy D + ((-2*c)*(2*c) + (c*c)*energy M) = _
    change energy D = 2 at h
    rw [h,he]
    grind
  have hpos : 1 ≤ c := hij
  have hle : 1 ≤ c*c := by
    have := Int.mul_le_mul_of_nonneg_left hpos (show 0 ≤ c by omega)
    omega
  have h0 : energy B ≤ 0 := by omega
  have hn0 : 0 ≤ energy B := sumNN _ (fun _ => sqNN _)
  have hc : c = 1 := by
    have := Int.mul_le_mul_of_nonneg_left hpos (show 0 ≤ c by omega)
    omega
  have hdm : D = M := by
    funext k l
    have e := congrFun (energyZero h0 k) l
    change (1*D k l + (-c)*M k l) = 0 at e
    rw [hc] at e
    omega
  refine ⟨i,j,hne,?_⟩
  intro x y
  have hd1 : mv D y = lin 1 (mv A y) (-1) (mv (tr A) y) := by
    funext k
    exact dotL _ _ _ _ _
  have hm1 : mv M y = lin (y j) (unit i) (-(y i)) (unit j) := by
    funext k
    unfold mv M
    rw [dotL,dotComm (unit j),dotComm (unit i),dotUnit,dotUnit]
    unfold lin
    grind
  have hxy := congrArg (dot x) (hd1.symm.trans ((congrArg (fun N => mv N y) hdm).trans hm1))
  rw [dotR,dotR,dotUnit,dotUnit,pairTr (tr A),show tr (tr A) = A from rfl] at hxy
  grind

theorem fiveFromTrace {A : Mat n} {d T : Int} {v w : Vec n}
    (J : Chain A) (J' : Chain (tr A))
    (hr : right A d v) (hl : right (tr A) d w)
    (hd : 2 ≤ d) (hv : v ≠ zero n) (hw : w ≠ zero n)
    (hf : energy A = d*d + 1) (htr : traceSq A = d*d)
    (ho : 0 ≤ dot v w) (ht : 0 < T) (hm : T*dot v w = d^4) :
    2*(d-1)*T < d^3 ∧ T < d^2 ∧ T < d*(d+1) := by
  have h : energy (diff A) = 2 := by rw [skewEnergy,hf,htr]; omega
  obtain ⟨i,j,hij,hs⟩ := skewOfEnergy h
  exact torsionFive J J' hs hij hr hl hd hv hw hf ho ht hm


end LongChain

#print axioms LongChain.twoSquares
#print axioms LongChain.witness
#print axioms LongChain.cost
#print axioms LongChain.height
#print axioms LongChain.torsionFive
#print axioms LongChain.skewEnergy
#print axioms LongChain.skewOfEnergy
#print axioms LongChain.fiveFromTrace
