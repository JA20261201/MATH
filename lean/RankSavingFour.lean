import RankSavingXor

/-! Four-bit XOR with rational nodes. The grid and high correction are integral
for every q ≥ 32. The matched laws and eventual rank use RankSavingBounds. -/
open RankSaving
namespace Saving.Four

def nodes : List ℚ := [0,1,-1,2,-2,3,-3,4,-4,6,-6,8,-8,4/3,-4/3]
def J : Axes := ⟨1/105,1/105,105^2⟩
def S : ℚ := 1576575*2^20
def scaled (x : ℚ) : Prop := ∃ z : ℤ, S*x=z

set_option maxHeartbeats 3000000 in
theorem mom16 : mom nodes 16 = 1186/9 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem mom15 : mom nodes 15 = 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem nodeChecks : ∀ b ∈ nodes,
    let w := weight nodes b
    (105*b:ℚ) = ((105*b:ℚ).num:ℚ) ∧
    S*105*w = ((S*105*w).num:ℚ) ∧
    S*105*w*b^17 = ((S*105*w*b^17).num:ℚ) := by decide +kernel

theorem scaledNode (b : ℚ) (hb : b ∈ nodes) (x y z t : ℤ) :
    let v : Axes := ⟨x,y,z⟩
    let w := weight nodes b
    scaled (c0 b w 14 v J - w*b^16) ∧ scaled (c1 b w 14 v J - w*b^15) ∧
    scaled (hi b w t v J) := by
  obtain ⟨he,ha,hg⟩ := nodeChecks b hb
  generalize weight nodes b = w at ha hg ⊢
  let e := (105*b:ℚ).num
  let a := (S*105*w).num
  let g := (S*105*w*b^17).num
  let p : ℤ := 143*2^20
  dsimp only
  refine ⟨⟨p*(1-e*x)*(1-e*y)*z+g*(e*x*y-x-y),?_⟩,
          ⟨p*105*(x+y-2*e*x*y)*z-105*g*x*y,?_⟩,
          ⟨a*(x*y*(105*t-e)+x+y),?_⟩⟩ <;>
    simp only [p,e,a,g,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_one,
      Int.cast_ofNat,←he,←ha,←hg,c0,c1,hi,J] <;> unfold S <;> ring

end Saving.Four
#print axioms Saving.Four.scaledNode
#print axioms Saving.Four.mom16
#print axioms Saving.Four.mom15



namespace Saving.Four
abbrev W := BitVec 4

private def bitSign (a x : Bool) : ℤ := if a && x then -1 else 1

private theorem bitSign_xor (a x y : Bool) :
    bitSign a (x ^^ y) = bitSign a x * bitSign a y := by
  revert a x y
  decide +kernel

/-- Node positions 0 through 14 label the fifteen nontrivial Walsh characters. -/
def char4 (b : ℚ) (x : W) : ℤ :=
  let i := BitVec.ofNat 4 (nodes.idxOf b + 1)
  bitSign i[0] x[0] * bitSign i[1] x[1] * bitSign i[2] x[2] * bitSign i[3] x[3]

def coords (x y z : W) (b : ℚ) : RankSaving.Axes :=
  ⟨char4 b x, char4 b y, char4 b z⟩

theorem char4_xor (b : ℚ) (x y : W) :
    char4 b (x ^^^ y) = char4 b x * char4 b y := by
  simp only [char4, BitVec.getElem_xor, bitSign_xor]
  ac_rfl

private theorem char4_sum : ∀ u : W,
    RankSaving.total nodes (fun b => (char4 b u : ℚ)) =
      16 * (if u = 0 then 1 else 0) - 1 := by
  decide +kernel

theorem walshSum (x y z : W) :
    RankSaving.total nodes (fun b => RankSaving.cube (coords x y z b)) =
      16 * (if x ^^^ y = z then 1 else 0) - 1 := by
  have h := char4_sum (x ^^^ y ^^^ z)
  have hz : (x ^^^ y ^^^ z = 0) ↔ x ^^^ y = z := BitVec.xor_eq_zero_iff
  simp only [char4_xor, Int.cast_mul, hz] at h
  exact h

end Saving.Four

#print axioms Saving.Four.walshSum

namespace Saving.Four
def raw (x y z : W) (t : ℤ) :=
  total nodes (fun b => RankSaving.piece b (weight nodes b) t 14 (coords x y z b) J)

def approx (x y z : W) (t : ℤ) :=
  (1576575:ℚ) * raw x y z t / (16 * (t:ℚ)^2)

/-- Each summand uses the same rational linear form on the two inputs. -/
theorem fifteenProducts (t : ℤ) :
    ∃ u v : ℚ → W → ℚ, ∀ x y z,
      approx x y z t = total nodes (fun b => u b x * u b y * v b z) := by
  let s : ℚ := 1576575/(16*(t:ℚ)^2)
  refine ⟨fun b x => ((t:ℚ)-b)*char4 b x + 1/105,
    fun b z => s*((char4 b z:ℚ)+weight nodes b*RankSaving.geom b t 16*105^2),?_⟩
  intro x y z
  have r : approx x y z t = s * raw x y z t := by
    unfold approx s; ring
  rw [r,raw,rescale]
  congr 1
  funext b
  simp only [RankSaving.piece,J,coords]
  rw [mul_left_comm s]

theorem symmetric (x y z : W) (t : ℤ) :
    approx x y z t = approx y x z t := by
  obtain ⟨u,v,e⟩ := fifteenProducts t
  rw [e x y z,e y x z]
  congr 1
  funext b
  rw [mul_comm (u b x)]

noncomputable def approxTensor (t : ℤ) : Ten W := fun y z i => approx i y z t

/-- Complex CP rank at most fifteen, with symmetry in the two input slots. -/
theorem fifteen (t : ℤ) : CP (liftC (approxTensor t)) 15 ∧ sym (approxTensor t) := by
  obtain ⟨u,v,e⟩ := fifteenProducts t
  refine ⟨⟨Fin nodes.length,inferInstance,by rw [Fintype.card_fin]; exact le_rfl,
      fun i x => u (nodes.get i) x,fun i y => u (nodes.get i) y,fun i z => v (nodes.get i) z,?_⟩,?_⟩
  · intro y z i
    change ((approx i y z t:ℝ):ℂ) = _
    rw [e]
    unfold total
    conv_lhs => rw [← List.ofFn_get nodes,List.map_ofFn,List.sum_ofFn]
    simp
  intro y z i
  exact congrArg (fun x : ℚ => (x:ℝ)) (symmetric i y z t)

end Saving.Four
#print axioms Saving.Four.fifteenProducts
#print axioms Saving.Four.symmetric
#print axioms Saving.Four.fifteen

noncomputable section
open Matrix Finset RankSaving
namespace Saving.Four
def table : Ten W := fun y z i => if i ^^^ y = z then 1 else 0
def target := (1576575:ℝ) • table

def words : Fin 16 ≃ W :=
  ⟨fun i => ⟨i⟩, fun x => x.toFin, fun _ => rfl, fun _ => rfl⟩

scoped instance : Fintype W := Fintype.ofEquiv (Fin 16) words

lemma cardWords : Fintype.card W = 16 := by
  rw [← Fintype.card_congr words, Fintype.card_fin]

/-- The leading row is the constant character. All other rows use the given nodes. -/
def walsh : Matrix W W ℚ := Matrix.of fun j x =>
  Fin.cases (motive := fun _ : Fin 16 => ℚ) 1
    (fun k : Fin 15 => (char4 (nodes.get k) x : ℚ)) j.toFin

lemma sumWalsh (i y z : W) :
    ∑ j, walsh j i * walsh j y * walsh j z =
      16 * (if i ^^^ y = z then 1 else 0) := by
  rw [← words.sum_comp, Fin.sum_univ_succ]
  have h := walshSum i y z
  unfold total at h
  conv_lhs at h => rw [← List.ofFn_get nodes, List.map_ofFn, List.sum_ofFn]
  simp only [walsh, of_apply, words, Equiv.coe_fn_mk, Fin.cases_zero,
    Fin.cases_succ, one_mul]
  exact (eq_sub_iff_add_eq'.mp h)

lemma walsh_zero (j : W) : walsh j 0 = 1 := by
  obtain ⟨k, rfl⟩ := words.surjective j
  cases k using Fin.cases <;> simp [walsh, words, char4, bitSign]

lemma diagonal : rationalDiag table := by
  have h : walshᵀ * walsh = (16:ℚ) • (1 : Matrix W W ℚ) := by
    apply Matrix.ext; intro i j
    have e := sumWalsh i j 0
    have hz : (i ^^^ j = 0) ↔ i = j := BitVec.xor_eq_zero_iff
    simp only [walsh_zero, mul_one, hz] at e
    simpa [Matrix.mul_apply, Matrix.one_apply] using e
  have v := congrArg Matrix.det h
  rw [det_mul, det_transpose, det_smul, det_one] at v
  refine ⟨walsh, fun _ => 1/16, ?_, by norm_num, ?_⟩
  · intro z; rw [z] at v; norm_num [cardWords] at v
  intro y z i
  have e := congrArg (fun a : ℚ => (a:ℝ)) (sumWalsh i y z)
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_ofNat, mul_assoc] at e
  simp only [table, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, mul_assoc, ← mul_sum, e]
  split <;> norm_num

lemma td : rationalDiag target := by
  simpa [target] using (rationalScale (L := 1576575) diagonal (by decide))

end Saving.Four

#print axioms Saving.Four.td

namespace Saving.Four
def high (i y z : W) (t : ℚ) :=
  total nodes (fun b => hi b (weight nodes b) t (coords i y z b) J)

lemma linearHigh (i y z : W) (t : ℚ) :
    high i y z t = high i y z 0 + t*(high i y z 1 - high i y z 0) := by
  unfold high total
  generalize nodes = xs
  suffices a : ∀ s : List ℚ,
      (s.map (fun b => hi b (weight xs b) t (coords i y z b) J)).sum =
      (s.map (fun b => hi b (weight xs b) 0 (coords i y z b) J)).sum +
      t*((s.map (fun b => hi b (weight xs b) 1 (coords i y z b) J)).sum -
        (s.map (fun b => hi b (weight xs b) 0 (coords i y z b) J)).sum) from a xs
  intro s
  induction s with
  | nil => simp
  | cons b s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold RankSaving.hi; ring

end Saving.Four

namespace Saving.Four
open RankSaving

private lemma scaledSum (f : ℚ → ℚ) (h : ∀ b ∈ nodes, scaled (f b)) :
    scaled (total nodes f) := by
  have any (xs : List ℚ) (hx : ∀ b ∈ xs, scaled (f b)) : scaled (total xs f) := by
    induction xs with
    | nil => exact ⟨0,by simp [total]⟩
    | cons b xs ih =>
      obtain ⟨u,hu⟩ := hx b (by simp)
      obtain ⟨v,hv⟩ := ih (fun c hc => hx c (by simp [hc]))
      exact ⟨u+v,by rw [Int.cast_add,← hu,← hv,← mul_add]; simp [total]⟩
  exact any nodes h

lemma restored (f : ℚ → ℚ) (k : ℕ) (h : ∀ b ∈ nodes, scaled (f b - weight nodes b*b^k))
    (hk : scaled (mom nodes k)) : scaled (total nodes f) := by
  obtain ⟨a,ha⟩ := scaledSum _ h
  obtain ⟨c,hc⟩ := hk
  refine ⟨a+c,?_⟩
  rw [Int.cast_add,← ha,← hc,← mul_add]
  unfold mom
  have r := addTotal nodes (fun b => f b - weight nodes b*b^k) (fun b => weight nodes b*b^k) 1
  simpa using congrArg (fun x => S*x) r

set_option maxHeartbeats 1500000 in
lemma sparse (i y z : W) :
    ∃ a c f g : ℤ, ∀ t : ℤ, t ≠ 0 →
    16777216 * (t:ℝ)^2 * approxTensor t y z i =
      (a:ℝ)+t*c+(16777216*(t:ℝ)^2)*target y z i+(t:ℝ)^17*((f:ℝ)+t*g) := by
  let v := coords i y z
  have node (b : ℚ) (hb : b ∈ nodes) :=
    scaledNode b hb (char4 b i) (char4 b y) (char4 b z)
  obtain ⟨a,ha⟩ := restored (fun b => c0 b (weight nodes b) 14 (v b) J) 16
    (fun b hb => (node b hb 0).1) (by
      rw [mom16]; exact ⟨1576575/9*2^20*1186,by norm_num [S]⟩)
  obtain ⟨c,hc⟩ := restored (fun b => c1 b (weight nodes b) 14 (v b) J) 15
    (fun b hb => (node b hb 0).2.1) (by rw [mom15]; exact ⟨0,by simp⟩)
  have scaledH (t : ℤ) : scaled (high i y z t) :=
    scaledSum _ (fun b hb => (node b hb t).2.2)
  obtain ⟨f,hf⟩ := scaledH 0
  obtain ⟨g,hg⟩ := scaledH 1
  norm_num only [Int.cast_zero,Int.cast_one] at hf hg
  refine ⟨a,c,f,g-f,?_⟩
  intro t nt
  have e : 16777216*(t:ℚ)^2*approx i y z t = (a:ℚ)+t*c+(16777216*(t:ℚ)^2)*
      (1576575*(if i ^^^ y = z then 1 else 0 : ℚ))+(t:ℚ)^17*((f:ℚ)+t*((g-f:ℤ):ℚ)) := by
    have tt : (t:ℚ) ≠ 0 := by exact_mod_cast nt
    unfold approx
    rw [show 16777216*(t:ℚ)^2 = (2:ℚ)^20*(16*t^2) by ring,
        mul_assoc,mul_div_cancel₀ _ (by positivity)]
    unfold raw
    rw [rankSaving nodes t 14 J v (by decide +kernel) rfl,walshSum]
    change _ * (_ * (_ + _ + _ + (t:ℚ)^17*high i y z t)) = _
    rw [linearHigh,Int.cast_sub,← ha,← hc,← hf,← hg,show cube J = 1 by norm_num [cube,J]]
    unfold S
    ring
  by_cases h : i ^^^ y = z <;>
    simpa [target,table,h,approxTensor] using congrArg (fun x : ℚ => (x:ℝ)) e
end Saving.Four

namespace Saving.Four
def approxQ (q : ℕ) := approxTensor ((2:ℤ)^((q+38)/15))
def precision (q : ℕ) := 24+2*((q+38)/15)
lemma precisionSteps (q : ℕ) : precision q = 24+2*stepGrid 14 (q+24) := by
  unfold precision stepGrid; omega

lemma targetInt : integerRows target := by
  intro y z i
  by_cases h : i ^^^ y = z
  · exact ⟨1576575,by simp [target,table,h]⟩
  exact ⟨0,by simp [target,table,h]⟩

lemma scales {q : ℕ} (hq : 32 ≤ q) :
    let t := (2:ℝ)^((q+38)/15)
    1 ≤ t ∧ rootScale 14 q ≤ t ∧ t ≤ 8*rootScale 14 q ∧
      ∃ u v : ℕ, (u:ℝ) ≤ 16384 ∧ t^15 = 16777216*2^q*(u:ℝ) ∧ 2^q = 16777216*t^2*(v:ℝ) := by
  let k := (q+38)/15
  obtain ⟨lo,up⟩ := comparable (n:=14) (q:=q) (by decide) (by omega)
  have x := scaleOne 14 q
  change 1 ≤ (2:ℝ)^k ∧ _
  refine ⟨one_le_pow₀ (by norm_num),?_,?_,2^(k*15-(24+q)),2^(q-(24+k*2)),?_,?_,?_⟩
  · exact lo.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by unfold k stepGrid; omega : stepGrid 14 q ≤ k))
  · have h : (2:ℝ)^k ≤ 4*value 14 q := by
      unfold value
      rw [show (4:ℝ)=2^2 by norm_num,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      unfold k stepGrid; omega
    change (2:ℝ)^k ≤ _; linarith
  · push_cast
    exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by unfold k;omega : k*15-(24+q) ≤ 14))
      (by norm_num)
  · push_cast
    rw [show (16777216:ℝ) = 2^24 by norm_num,← pow_mul,← pow_add,← pow_add,Nat.add_sub_of_le
      (by unfold k; omega : 24+q ≤ k*15)]
  push_cast
  rw [show (16777216:ℝ) = 2^24 by norm_num,← pow_mul,← pow_add,← pow_add,Nat.add_sub_of_le
    (by unfold k; omega : 24+k*2 ≤ q)]

lemma fixedBound (a : W → W → W → ℤ) :
    ∃ C ≥ (1:ℝ), bound (ι:=W) (fun i j k => (a k i j:ℝ)) C := by
  obtain ⟨c,h,b⟩ := bounded (fun p : W × W × W => (a p.1 p.2.1 p.2.2:ℝ))
  exact ⟨c,h,fun i j k => b (k,i,j)⟩

def admissible (q : ℕ) (C : ℝ) (B E : Ten W) :=
  CP (liftC (approxQ q)) 15 ∧ sym (approxQ q) ∧ model target (approxQ q) B E (2^q) ∧
  integerRows B ∧ integerRows ((2:ℝ)^q • approxQ q) ∧
  integerRows ((2:ℝ)^(precision q) • approxQ q) ∧
  bound B (C*rootScale 14 q) ∧ fro E*rootScale 14 q ≤ C * fro target

set_option maxHeartbeats 2000000 in
theorem constructed : ∃ C ≥ (1:ℝ), ∀ q ≥ 32, ∃ B E, admissible q C B E := by
  choose a c f g h using sparse
  let ra := fun y z i => (a i y z:ℝ)
  let rc := fun y z i => (c i y z:ℝ)
  let rf := fun y z i => (f i y z:ℝ)
  let rg := fun y z i => (g i y z:ℝ)
  obtain ⟨a',_,ba⟩ := fixedBound a
  obtain ⟨c',_,bc⟩ := fixedBound c
  obtain ⟨f',_,bf⟩ := fixedBound f
  obtain ⟨g',hg,bg⟩ := fixedBound g
  let K := max (max a' c') (max f' g')
  have hs : a' ≤ K ∧ c' ≤ K ∧ f' ≤ K ∧ g' ≤ K := by unfold K; simp
  obtain ⟨ha,hc,hf,hg'⟩ := hs
  have kp : 0 ≤ K := by linarith
  have pt := froPos (diagRegular (rationalComplex td)) (by rw [cardWords]; decide)
  let C := max (262144*K) (Real.sqrt ((D W)^3)*(2*K)/fro target)
  have c1 : 262144*K ≤ C := le_max_left _ _
  have c2 : Real.sqrt ((D W)^3)*(2*K) ≤ C*fro target :=
    (div_le_iff₀ pt).mp (le_max_right _ _)
  refine ⟨C,by linarith,?_⟩
  intro q hq
  let t : ℝ := 2^((q+38)/15)
  obtain ⟨ht,lo,up,u,v,hu,e,b⟩ := scales hq
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let B := (u:ℝ) • (rf + t • rg)
  let E := (1/(16777216*t^2)) • (ra + t • rc)
  have wholeT : whole t := powWhole _
  have ib : integerRows B := sumGrid (natWhole _) wholeT
    (fun i j k => ⟨f k i j,rfl⟩) (fun i j k => ⟨g k i j,rfl⟩)
  have sys : model target (approxQ q) B E (2^q) := by
    intro y z; funext i
    have r := h i y z ((2:ℤ)^((q+38)/15)) (by positivity)
    push_cast at r
    change 16777216*t^2 * approxQ q y z i = ra y z i + t*rc y z i +
      16777216*t^2*target y z i + t^17 * (rf y z i + t*rg y z i) at r
    change t^15 = _ at e
    rw [show t^17 = (16777216*2^q*u)*t^2 by rw [← e];ring] at r
    simp only [E,B,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    apply mul_left_cancel₀ (show (16777216:ℝ)*t^2 ≠ 0 by positivity)
    rw [r]; field_simp; ring
  have p : (2:ℝ)^precision q = 16777216*t^2 := by
    unfold precision t; rw [pow_add,mul_comm 2,pow_mul]; norm_num
  have le : integerRows ((16777216*t^2) • E) := by
    unfold E; rw [smul_smul,mul_one_div_cancel (by positivity)]
    exact sumGrid (s:=1) ⟨1,by simp⟩ wholeT
      (fun i j k => ⟨a k i j,rfl⟩) (fun i j k => ⟨c k i j,rfl⟩)
  have grid := gridInt targetInt ib sys (powWhole (precision q)) (powWhole _) (by rw [p]; exact le)
  have gridQ : integerRows ((2:ℝ)^q • approxQ q) := by
    rw [p] at grid
    change 2^q = 16777216*t^2*(v:ℝ) at b
    rw [b,mul_comm, mul_smul]
    exact fun i j k => whole_mul (natWhole v) (grid i j k)
  have h15 := fifteen ((2:ℤ)^((q+38)/15))
  refine ⟨B,E,h15.1,h15.2,sys,ib,gridQ,grid,?_,?_⟩
  · apply boundUp (sumBound (by positivity : 0 ≤ (u:ℝ)) ht kp (boundUp bf hf) (boundUp bg hg'))
    have x := scaleOne 14 q
    calc
      _ ≤ (16384:ℝ)*(2*K*(8*rootScale 14 q)) := by gcongr
      _ = 262144*K * rootScale 14 q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c1 (by linarith)
  have be : bound E ((1/(16777216*t^2))*(2*K*t)) :=
    sumBound (by positivity) ht kp (boundUp ba ha) (boundUp bc hc)
  have fe := froUpper be (by positivity)
  calc
    _ ≤ fro E*t := mul_le_mul_of_nonneg_left lo (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((D W)^3)*(1/(16777216*t^2)*(2*K*t))*t :=
      mul_le_mul_of_nonneg_right fe tp.le
    _ = Real.sqrt ((D W)^3)*(2*K)/16777216 := by field_simp
    _ ≤ Real.sqrt ((D W)^3)*(2*K) := div_le_self (by positivity) (by norm_num)
    _ ≤ _ := c2


/-- At scale 1576575 all three rates match. This concerns the explicit fifteen-term
formula and does not assert optimality at every finite q. -/
theorem optimalFour :
    fullRank target ∧ heightLaw target 15 14 ∧ precisionLaw target 15 14 ∧
    (∃ C ≥ (1:ℝ), ∀ q ≥ 32, ∃ B E, admissible q C B E) ∧
    ∃ q₀ : ℕ, ∀ q ≥ q₀, CP (liftC (approxQ q)) 15 ∧ ¬border (approxQ q) 14 := by
  have ns := diagRegular (rationalComplex td)
  have dim : Fintype.card W = 1*(14+2) := cardWords
  have hl : heightLaw target 15 14 := heightSharp ns (l:=1) le_rfl dim
  refine ⟨originalRank (rationalComplex td),hl,precisionSharp td (l:=1) le_rfl dim,constructed,?_⟩
  obtain ⟨C,hC,h⟩ := constructed
  obtain ⟨_,_,η,hη,a,ha⟩ := hl C hC
  obtain ⟨b,hb⟩ := scaleEventually 14 (C/η)
  refine ⟨max (max a b) 32,?_⟩
  intro q hq
  obtain ⟨B,E,r,s,v,ib,_,_,hB,hE⟩ := h q (by omega)
  have pp := scaleOne 14 q
  have le : fro E ≤ η * fro target := by
    have e := (div_lt_iff₀ hη).mp (hb q (by omega))
    apply le_of_mul_le_mul_right _ (by linarith : 0 < rootScale 14 q)
    apply hE.trans
    rw [mul_right_comm η,mul_comm η]
    exact mul_le_mul_of_nonneg_right e.le (Real.sqrt_nonneg _)
  have t := ha q (by omega) (border_of_cp r) s v ib hB
    (one_le_mul_of_one_le_of_one_le hC pp) le
  exact ⟨r,t.2 le_rfl⟩
end Saving.Four
#print axioms Saving.Four.constructed
#print axioms Saving.Four.optimalFour

end
