import RankSavingLaw
import RankSavingBlocks

/-! The fixed three-bit scale. This file connects the Std-only entrywise
construction to the complex-rank and relative-error statements. -/
noncomputable section
open Matrix Finset RankSaving
namespace Saving.Xor

def walsh : Matrix Word Word ℚ := Matrix.of fun i j => char3 i j
def table : Ten Word := fun y z i => if i ^^^ y = z then 1 else 0
def target := (45:ℝ) • table

def words : Fin 8 ≃ Word :=
  ⟨fun i => ⟨i⟩,fun x => x.toFin,fun _ => rfl,fun _ => rfl⟩
scoped instance : Fintype Word := Fintype.ofEquiv (Fin 8) words
lemma cardWords : Fintype.card Word = 8 := by rw [← Fintype.card_congr words,Fintype.card_fin]
lemma sumWords {R : Type} [AddCommMonoid R] (f : Word → R) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0))))))) := by
  rw [← words.sum_comp]
  simp only [Fin.sum_univ_succ,Fintype.sum_empty];rfl

set_option maxHeartbeats 2000000 in
lemma orthInt (i j : Word) :
    ∑ k, char3 i k*char3 j k = if i=j then 8 else 0 := by
  rw [sumWords]; revert i j; decide +kernel

lemma walshInv : walsh.det ≠ 0 := by
  have e : walsh*walshᵀ = (8:ℚ) • (1 : Matrix Word Word ℚ) := by
    apply Matrix.ext; intro i j
    have h := congrArg (fun x : ℤ => (x:ℚ)) (orthInt i j)
    by_cases hi : i=j <;> simpa [Matrix.mul_apply,Matrix.one_apply,walsh,hi] using h
  have v := congrArg Matrix.det e
  rw [det_mul,det_transpose,det_smul,det_one] at v
  intro z; rw [z] at v; norm_num [cardWords] at v

lemma diagonal : rationalDiag table := by
  refine ⟨walsh,fun _ => 1/8,walshInv,by norm_num,?_⟩
  intro y z i
  have e : ∑ j, term3 j i y z = 8*(if i ^^^ y = z then 1 else 0 : ℤ) := by
    rw [sumWords,show term3 0 i y z = 1 by
      have h : ∀ j : Word, char3 0 j = 1 := by decide +kernel
      simp only [term3,h,one_mul]]
    exact walshTable i y z
  have h := congrArg (fun a : ℤ => (a:ℝ)) e
  simp only [Int.cast_sum,term3,Int.cast_mul,Int.cast_ofNat] at h
  simp only [table,walsh,of_apply,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_intCast]
  simp only [mul_assoc] at h ⊢
  rw [← mul_sum,h]; split <;> norm_num

lemma td : rationalDiag target := by
  simpa [target] using (rationalScale (L:=45) diagonal (by decide))

def approxTensor (t : ℤ) : Ten Word := fun y z i => approx i y z t
lemma seven (t : ℤ) : CP (liftC (approxTensor t)) 7 ∧ sym (approxTensor t) := by
  obtain ⟨xs,u,v,h,e⟩ := sevenProducts t
  refine ⟨⟨Fin xs.length,inferInstance,by simpa,
      fun i x => u (xs.get i) x,fun i y => u (xs.get i) y,fun i z => v (xs.get i) z,?_⟩,?_⟩
  · intro y z i
    change ((approx i y z t:ℝ):ℂ) = _
    dsimp only at e; rw [e]; unfold total
    conv_lhs => rw [← List.ofFn_get xs,List.map_ofFn,List.sum_ofFn]
    simp
  intro y z i
  exact congrArg (fun x : ℚ => (x:ℝ)) (RankSaving.symmetric i y z t)

def high (i y z : Word) (t : ℚ) :=
  total centered (fun b => hi b (weight centered b) t (coords i y z b) ones)

lemma linearHigh (i y z : Word) (t : ℚ) :
    high i y z t = high i y z 0 + t*(high i y z 1 - high i y z 0) := by
  unfold high total
  generalize centered = xs
  suffices a : ∀ s : List ℚ,
      (s.map (fun b => hi b (weight xs b) t (coords i y z b) ones)).sum =
      (s.map (fun b => hi b (weight xs b) 0 (coords i y z b) ones)).sum +
      t*((s.map (fun b => hi b (weight xs b) 1 (coords i y z b) ones)).sum -
        (s.map (fun b => hi b (weight xs b) 0 (coords i y z b) ones)).sum) from a xs
  intro s
  induction s with
  | nil => simp
  | cons b s ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold RankSaving.hi; ring

set_option maxHeartbeats 800000 in
lemma sparse (i y z : Word) :
    ∃ a c f g : ℤ, ∀ t : ℤ, t ≠ 0 →
    128 * (t:ℝ)^2 * approxTensor t y z i =
      (a:ℝ)+t*c+(128*(t:ℝ)^2)*target y z i+(t:ℝ)^9*((f:ℝ)+t*g) := by
  let v := coords i y z
  have node (b : ℚ) (hb : b ∈ centered) :=
    scaledNode b hb (char3 (idx b) i) (char3 (idx b) y) (char3 (idx b) z)
  obtain ⟨a,ha⟩ := scaledSum centered (fun b => c0 b (weight centered b) 6 (v b) ones)
    (fun b hb => (node b hb 0).1)
  obtain ⟨c,hc⟩ := scaledSum centered (fun b => c1 b (weight centered b) 6 (v b) ones)
    (fun b hb => (node b hb 0).2.1)
  have scaledH (t : ℤ) : scaled (high i y z t) :=
    scaledSum centered _ (fun b hb => (node b hb t).2.2)
  obtain ⟨f,hf⟩ := scaledH 0
  obtain ⟨g,hg⟩ := scaledH 1
  norm_num only [Int.cast_zero,Int.cast_one] at hf hg
  refine ⟨a,c,f,g-f,?_⟩
  intro t nt
  have e : 128*(t:ℚ)^2*approx i y z t = (a:ℚ)+t*c+(128*(t:ℚ)^2)*
      (45*((if i ^^^ y = z then 1 else 0 : ℤ):ℚ))+(t:ℚ)^9*((f:ℚ)+t*((g-f:ℤ):ℚ)) := by
    have tt : (t:ℚ) ≠ 0 := by exact_mod_cast nt
    unfold approx
    rw [mul_div_cancel₀ _ (by positivity)]
    unfold sevenRaw
    rw [rankSaving centered t 6 ones v (by decide +kernel) rfl,walshSum]
    change 720 * (_ + _ + _ + (t:ℚ)^9*high i y z t) = _
    rw [linearHigh,Int.cast_sub,← ha,← hc,← hf,← hg]
    ring
  by_cases h : i ^^^ y = z <;>
    simpa [target,table,h,approxTensor] using congrArg (fun x : ℚ => (x:ℝ)) e

def approxQ (q : ℕ) := approxTensor ((2:ℤ)^((q+13)/7))
def precision (q : ℕ) := 7+2*((q+13)/7)
lemma precisionSteps (q : ℕ) : precision q = 2*stepGrid 6 q + 9 := by
  unfold precision stepGrid; omega

lemma targetInt : integerRows target := by
  intro y z i
  by_cases h : i ^^^ y = z
  · exact ⟨45,by simp [target,table,h]⟩
  exact ⟨0,by simp [target,table,h]⟩

lemma scales {q : ℕ} (hq : 15 ≤ q) :
    let t := (2:ℝ)^((q+13)/7)
    1 ≤ t ∧ rootScale 6 q ≤ t ∧ t ≤ 4*rootScale 6 q ∧
      ∃ u v : ℕ, (u:ℝ) ≤ 64 ∧ t^7 = 128*2^q*(u:ℝ) ∧ 2^q = 128*t^2*(v:ℝ) := by
  let k := (q+13)/7
  have h : 2^k = (2:ℝ)*value 6 q := by
    unfold value; rw [← pow_succ',show k = stepGrid 6 q + 1 by unfold k stepGrid; omega]
  obtain ⟨lo,up⟩ := comparable (n:=6) (q:=q) (by decide) (by omega)
  have x := scaleOne 6 q
  change 1 ≤ (2:ℝ)^k ∧ _
  refine ⟨one_le_pow₀ (by norm_num),?_,?_,2^(k*7-(7+q)),2^(q-(7+k*2)),?_,?_,?_⟩
  · change _ ≤ (2:ℝ)^k; linarith
  · change (2:ℝ)^k ≤ _; linarith
  · push_cast
    exact le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by unfold k;omega : k*7-(7+q) ≤ 6))
      (by norm_num)
  · push_cast
    rw [show (128:ℝ) = 2^7 by norm_num,← pow_mul,← pow_add,← pow_add,Nat.add_sub_of_le
      (by unfold k; omega : 7+q ≤ k*7)]
  push_cast
  rw [show (128:ℝ) = 2^7 by norm_num,← pow_mul,← pow_add,← pow_add,Nat.add_sub_of_le
    (by unfold k; omega : 7+k*2 ≤ q)]

lemma fixedBound (a : Word → Word → Word → ℤ) :
    ∃ C ≥ (1:ℝ), bound (ι:=Word) (fun i j k => (a k i j:ℝ)) C := by
  obtain ⟨c,h,b⟩ := bounded (fun p : Word × Word × Word => (a p.1 p.2.1 p.2.2:ℝ))
  exact ⟨c,h,fun i j k => b (k,i,j)⟩

def admissible (q : ℕ) (C : ℝ) (B E : Ten Word) :=
  CP (liftC (approxQ q)) 7 ∧ sym (approxQ q) ∧ model target (approxQ q) B E (2^q) ∧
  integerRows B ∧ integerRows ((2:ℝ)^q • approxQ q) ∧
  integerRows ((2:ℝ)^(precision q) • approxQ q) ∧
  bound B (C*rootScale 6 q) ∧ fro E*rootScale 6 q ≤ C * fro target

set_option maxHeartbeats 2000000 in
theorem constructed : ∃ C ≥ (1:ℝ), ∀ q ≥ 15, ∃ B E, admissible q C B E := by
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
  let C := max (512*K) (Real.sqrt ((D Word)^3)*(2*K)/fro target)
  have c1 : 512*K ≤ C := le_max_left _ _
  have c2 : Real.sqrt ((D Word)^3)*(2*K) ≤ C*fro target :=
    (div_le_iff₀ pt).mp (le_max_right _ _)
  refine ⟨C,by linarith,?_⟩
  intro q hq
  let t : ℝ := 2^((q+13)/7)
  obtain ⟨ht,lo,up,u,v,hu,e,b⟩ := scales hq
  have tp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let B := (u:ℝ) • (rf + t • rg)
  let E := (1/(128*t^2)) • (ra + t • rc)
  have wholeT : whole t := powWhole _
  have ib : integerRows B := sumGrid (natWhole _) wholeT
    (fun i j k => ⟨f k i j,rfl⟩) (fun i j k => ⟨g k i j,rfl⟩)
  have sys : model target (approxQ q) B E (2^q) := by
    intro y z; funext i
    have r := h i y z ((2:ℤ)^((q+13)/7)) (by positivity)
    push_cast at r
    change 128*t^2 * approxQ q y z i = ra y z i + t*rc y z i +
      128*t^2*target y z i + t^9 * (rf y z i + t*rg y z i) at r
    change t^7 = _ at e
    rw [show t^9 = (128*2^q*u)*t^2 by rw [← e];ring] at r
    simp only [E,B,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    apply mul_left_cancel₀ (show (128:ℝ)*t^2 ≠ 0 by positivity)
    rw [r]; field_simp; ring
  have p : (2:ℝ)^precision q = 128*t^2 := by
    unfold precision t; rw [pow_add,mul_comm 2,pow_mul]; norm_num
  have le : integerRows ((128*t^2) • E) := by
    unfold E; rw [smul_smul,mul_one_div_cancel (by positivity)]
    exact sumGrid (s:=1) ⟨1,by simp⟩ wholeT
      (fun i j k => ⟨a k i j,rfl⟩) (fun i j k => ⟨c k i j,rfl⟩)
  have grid := gridInt targetInt ib sys (powWhole (precision q)) (powWhole _) (by rw [p]; exact le)
  have gridQ : integerRows ((2:ℝ)^q • approxQ q) := by
    rw [p] at grid
    change 2^q = 128*t^2*(v:ℝ) at b
    rw [b,mul_comm, mul_smul]
    exact fun i j k => whole_mul (natWhole v) (grid i j k)
  have h7 := seven ((2:ℤ)^((q+13)/7))
  refine ⟨B,E,h7.1,h7.2,sys,ib,gridQ,grid,?_,?_⟩
  · apply boundUp (sumBound (by positivity : 0 ≤ (u:ℝ)) ht kp (boundUp bf hf) (boundUp bg hg'))
    have x := scaleOne 6 q
    calc
      _ ≤ (64:ℝ)*(2*K*(4*rootScale 6 q)) := by gcongr
      _ = 512*K * rootScale 6 q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c1 (by linarith)
  have be : bound E ((1/(128*t^2))*(2*K*t)) :=
    sumBound (by positivity) ht kp (boundUp ba ha) (boundUp bc hc)
  have fe := froUpper be (by positivity)
  calc
    _ ≤ fro E*t := mul_le_mul_of_nonneg_left lo (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((D Word)^3)*(1/(128*t^2)*(2*K*t))*t :=
      mul_le_mul_of_nonneg_right fe tp.le
    _ = Real.sqrt ((D Word)^3)*(2*K)/128 := by field_simp
    _ ≤ Real.sqrt ((D Word)^3)*(2*K) := div_le_self (by positivity) (by norm_num)
    _ ≤ _ := c2


/-- At scale 45 all three rates match. This concerns the explicit seven-term
formula and does not assert optimality at every finite q. -/
theorem optimal45 :
    fullRank target ∧ heightLaw target 7 6 ∧ precisionLaw target 7 6 ∧
    (∃ C ≥ (1:ℝ), ∀ q ≥ 15, ∃ B E, admissible q C B E) ∧
    ∃ q₀ : ℕ, ∀ q ≥ q₀, CP (liftC (approxQ q)) 7 ∧ ¬border (approxQ q) 6 := by
  have ns := diagRegular (rationalComplex td)
  have dim : Fintype.card Word = 1*(6+2) := cardWords
  have hl : heightLaw target 7 6 := heightSharp ns (l:=1) le_rfl dim
  refine ⟨originalRank (rationalComplex td),hl,precisionSharp td (l:=1) le_rfl dim,constructed,?_⟩
  obtain ⟨C,hC,h⟩ := constructed
  obtain ⟨_,_,η,hη,a,ha⟩ := hl C hC
  obtain ⟨b,hb⟩ := scaleEventually 6 (C/η)
  refine ⟨max (max a b) 15,?_⟩
  intro q hq
  obtain ⟨B,E,r,s,v,ib,_,_,hB,hE⟩ := h q (by omega)
  have pp := scaleOne 6 q
  have le : fro E ≤ η * fro target := by
    have e := (div_lt_iff₀ hη).mp (hb q (by omega))
    apply le_of_mul_le_mul_right _ (by linarith : 0 < rootScale 6 q)
    apply hE.trans
    rw [mul_right_comm η,mul_comm η]
    exact mul_le_mul_of_nonneg_right e.le (Real.sqrt_nonneg _)
  have t := ha q (by omega) (border_of_cp r) s v ib hB
    (one_le_mul_of_one_le_of_one_le hC pp) le
  exact ⟨r,t.2 le_rfl⟩
end Saving.Xor

#print axioms Saving.Xor.constructed
#print axioms Saving.Xor.optimal45
end

/-! ## Projection from the original grid to Walsh coordinates -/
noncomputable section
open Matrix Finset
namespace Saving.Template
open RankSaving
variable {ι : Type} [Fintype ι]

def box (a b c : Vec ι) : Ten ι := fun y z i => a i*b y*c z

def proj (a b c : Vec ι) : Ten ι →ₗ[ℝ] ℝ where
  toFun A := ∑ i, ∑ y, ∑ z, a i*b y*c z*A y z i
  map_add' A B := by simp [mul_add,sum_add_distrib]
  map_smul' s A := by simp [mul_sum,mul_left_comm]

lemma boxProj (a b c f g h : Vec ι) : proj a b c (box f g h) =
    (a ⬝ᵥ f)*(b ⬝ᵥ g)*(c ⬝ᵥ h) := by
  rw [mul_assoc]; simp only [proj,LinearMap.coe_mk,AddHom.coe_mk,box,dotProduct,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  ring

lemma projWhole {a b c : Vec ι} (ia : integral a) (ib : integral b) (ic : integral c)
    {T : Ten ι} (it : integerRows T) : whole (proj a b c T) :=
  whole_sum _ _ fun i _ => whole_sum _ _ fun y _ => whole_sum _ _ fun z _ =>
    whole_mul (whole_mul (whole_mul (ia i) (ib y)) (ic z)) (it y z i)

/-- The geometric assumptions hold for any choice of distinct unnormalised
Walsh characters, including blocks embedded in a larger Walsh system. -/
structure Walsh (ι : Type) [Fintype ι] (xs : List ℚ) (d : ℕ) where
  j : Vec ι
  f : ℚ → Vec ι
  ij : integral j
  if' : ∀ b ∈ xs, integral (f b)
  jj : j ⬝ᵥ j = 2^d
  fj : ∀ b ∈ xs, f b ⬝ᵥ j = 0
  ff : ∀ b ∈ xs, ∀ a ∈ xs, f b ⬝ᵥ f a = if a=b then 2^d else 0

variable {xs : List ℚ} {d : ℕ}
namespace Walsh
variable (w : Walsh ι xs d)

def input (m : ℕ) (b : ℚ) : Vec ι := ((2:ℝ)^m-b) • w.f b + w.j
def output (m : ℕ) (b : ℚ) : Vec ι :=
  w.f b + ((weight xs b:ℝ)*(RankSaving.geom b (2^m) 8:ℝ)) • w.j

def raw (m : ℕ) : Ten ι :=
  ∑ b ∈ xs.toFinset, box (w.input m b) (w.input m b) (w.output m b)
def high (m : ℕ) : Ten ι :=
  ∑ b ∈ xs.toFinset, (weight xs b:ℝ) •
    (box (w.input m b) (w.f b) w.j + box (w.f b) w.j w.j)

lemma highOne (m : ℕ) {b : ℚ} (hb : b ∈ xs) :
    proj (w.f b) w.j w.j (w.high m) = (weight xs b:ℝ)*((2:ℝ)^d)^3 := by
  unfold high; rw [map_sum,sum_eq_single_of_mem b (List.mem_toFinset.mpr hb)]
  · simp only [map_smul,map_add,boxProj,w.jj,dotProduct_comm w.j (w.f b),w.fj b hb,
      w.ff b hb b hb,ite_true,smul_eq_mul];ring
  intro a ha ne
  have e := List.mem_toFinset.mp ha
  simp [boxProj,dotProduct_comm w.j (w.f a),w.fj a e,w.ff b hb a e,ne]

lemma highTwo (m : ℕ) {b : ℚ} (hb : b ∈ xs) :
    proj (w.f b) (w.f b) w.j (w.high m) =
      (weight xs b:ℝ)*((2:ℝ)^m-b)*((2:ℝ)^d)^3 := by
  unfold high; rw [map_sum,sum_eq_single_of_mem b (List.mem_toFinset.mpr hb)]
  · simp [boxProj,w.jj,w.fj b hb,w.ff b hb b hb,input,dotProduct_add,dotProduct_smul];ring
  intro a ha ne
  simp [boxProj,w.ff b hb a (List.mem_toFinset.mp ha),ne]

lemma rawTwo (m : ℕ) {b : ℚ} (hb : b ∈ xs) :
    proj (w.f b) (w.f b) w.j (w.raw m) =
      (weight xs b:ℝ)*((2:ℝ)^m-b)*(((2:ℝ)^m)^9-(b:ℝ)^9)*((2:ℝ)^d)^3 := by
  unfold raw; rw [map_sum,sum_eq_single_of_mem b (List.mem_toFinset.mpr hb)]
  · have e : ((2:ℝ)^m-b)*(RankSaving.geom b (2^m) 8:ℝ) =
        ((2:ℝ)^m)^9-(b:ℝ)^9 := by exact_mod_cast RankSaving.telescope b (2^m) 8
    rw [← e]
    simp only [boxProj,w.jj,w.fj b hb,w.ff b hb b hb,input,output,dotProduct_add,
      dotProduct_smul,ite_true,smul_eq_mul,dotProduct_comm w.j (w.f b)]
    ring
  intro a ha ne
  simp [boxProj,input,dotProduct_add,dotProduct_smul,w.ff b hb a (List.mem_toFinset.mp ha),
    w.fj b hb,ne]

/-- The original-coordinate template equations, with no projected grid assumptions. -/
def realization (A B : Ten ι) (m q : ℕ) (L : ℤ) :=
  ((2:ℝ)^d*((2:ℝ)^m)^2) • A = (L:ℝ) • w.raw m ∧
  ((2:ℝ)^d*(2:ℝ)^q) • B = ((L:ℝ)*((2:ℝ)^m)^7) • w.high m

end Walsh

set_option maxHeartbeats 1000000 in
theorem template45 (w : Walsh ι xs d) (nd : xs.Nodup) (len : xs.length = 7)
    {A B : Ten ι} {m q : ℕ} {L : ℤ} (h : w.realization A B m q L)
    (grid : integerRows ((2:ℝ)^q • A)) (ib : integerRows B) :
    45 ∣ L := by
  apply walshObstruction xs nd len L ((2:ℤ)^d) ((2:ℤ)^q) m (q+d*3)
  · intro b hb
    let P := proj (w.f b) w.j w.j
    obtain ⟨z,hz⟩ := projWhole (w.if' b hb) w.ij w.ij ib
    refine ⟨2^q*z,?_⟩
    have e := congrArg P h.2
    unfold P at e
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,w.highOne m hb,hz] at e
    apply Rat.cast_injective (α:=ℝ)
    push_cast
    rw [pow_add,pow_mul]
    linear_combination -(2:ℝ)^q*e
  intro b hb
  let P := proj (w.f b) (w.f b) w.j
  obtain ⟨y,hy⟩ := projWhole (w.if' b hb) (w.if' b hb) w.ij grid
  obtain ⟨z,hz⟩ := projWhole (w.if' b hb) (w.if' b hb) w.ij ib
  rw [map_smul,smul_eq_mul] at hy
  refine ⟨y-(2^q)^2*z,?_⟩
  have e := congrArg P h.1
  have f := congrArg P h.2
  unfold P at e f
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,w.rawTwo m hb] at e
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,w.highTwo m hb,hz] at f
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  rw [pow_add,pow_mul,← hy]
  linear_combination -(2:ℝ)^q * e + (2:ℝ)^q*((2:ℝ)^m)^2*f
end Saving.Template
#print axioms Saving.Template.template45
end

/-! ## Odd divisors of the factorial for dyadic nodes -/
noncomputable section
open Matrix Finset RankSaving
namespace Saving.Template
variable {n D : ℕ} {xs : List ℚ}

lemma rising (nd : xs.Nodup) (len : xs.length = n+1) :
    ∑ b ∈ xs.toFinset, weight xs b * ∏ i ∈ range n, (b+(i:ℚ)) = 1 := by
  have h (k m : ℕ) (hk : m+k ≤ n) :
      ∑ b ∈ xs.toFinset, weight xs b * b^m * ∏ i ∈ range k, (b+(i:ℚ)) =
        if m+k=n then 1 else 0 := by
    induction k generalizing m with
    | zero =>
      simp only [range_zero,prod_empty,mul_one,Nat.add_zero,List.sum_toFinset _ nd]
      change mom xs m = _
      split
      next e => subst m; exact (moments n xs nd len).2
      exact (moments n xs nd len).1 m (by omega)
    | succ k ih =>
      have a := ih (m+1) (by omega)
      have b := ih m (by omega)
      rw [ite_eq_right (by omega : m+k ≠ n)] at b
      rw [show m+k.succ=m+1+k by omega,← a]
      have eq := congrArg (fun y : ℚ => (k:ℚ)*y) b
      simp only [mul_sum,mul_zero] at eq
      conv_rhs => rw [← add_zero (∑ x ∈ xs.toFinset, _),← eq,← sum_add_distrib]
      apply sum_congr rfl; intro x _
      rw [prod_range_succ,pow_succ]; ring
  simpa using h n 0 (by omega)

lemma progression (hd : D ∣ Nat.factorial n) (odd : Odd D) (z : ℤ) (k : ℕ) :
    (D:ℤ) ∣ ∏ i ∈ range n, (z+2^k*(i:ℤ)) := by
  have : NeZero D := ⟨(Nat.pos_of_dvd_of_pos hd (Nat.factorial_pos _)).ne'⟩
  let u := ZMod.unitOfCoprime (2^k) ((Nat.coprime_two_left.mpr odd).pow_left k)
  let a := ((↑u⁻¹ : ZMod D)*z).val
  have e : (u : ZMod D)*a = (z:ZMod D) := by
    unfold a; rw [ZMod.natCast_zmod_val,← mul_assoc,Units.mul_inv,one_mul]
  have c : (u : ZMod D) = 2^k := by simp [u]
  have h := hd.trans (Nat.factorial_dvd_ascFactorial a n)
  rw [← ZMod.natCast_eq_zero_iff, Nat.ascFactorial_eq_prod_range] at h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h ⊢
  rw [← e,← c]
  simp only [← mul_add,prod_mul_distrib,h,mul_zero]

def dyadic (x : ℚ) := ∃ (k : ℕ) (z : ℤ), (2:ℚ)^k*x=z
lemma dyMul {x y : ℚ} (hx : dyadic x) (hy : dyadic y) : dyadic (x*y) := by
  obtain ⟨k,z,e⟩ := hx; obtain ⟨l,w,d⟩ := hy
  exact ⟨k+l,z*w,by rw [Int.cast_mul,pow_add,← e,← d];ring⟩
lemma dyAdd {x y : ℚ} (hx : dyadic x) (hy : dyadic y) : dyadic (x+y) := by
  obtain ⟨k,z,e⟩ := hx; obtain ⟨l,w,d⟩ := hy
  exact ⟨k+l,2^l*z+2^k*w,by push_cast; rw [pow_add,← e,← d];ring⟩
lemma dySum {α : Type} (s : Finset α) (f : α → ℚ) (h : ∀ i ∈ s, dyadic (f i)) :
    dyadic (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact dyAdd (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

lemma nodeDiv (hd : D ∣ Nat.factorial n) (odd : Odd D) {b : ℚ} (h : dyadic b) :
    ∃ x, dyadic x ∧ (∏ i ∈ range n, (b+(i:ℚ))) = D*x := by
  obtain ⟨k,z,e⟩ := h
  obtain ⟨a,ha⟩ := progression hd odd z k
  refine ⟨(a:ℚ)/2^(k*n),⟨k*n,a,mul_div_cancel₀ _ (by positivity)⟩,?_⟩
  have d := congrArg (fun w : ℤ => (w:ℚ)) ha
  push_cast at d
  rw [← mul_div_assoc,← d,← e]
  simp only [← mul_add,prod_mul_distrib,prod_const,card_range,← pow_mul]
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem factorialDivisor (nd : xs.Nodup) (len : xs.length = n+1)
    (hd : D ∣ Nat.factorial n) (odd : Odd D) {L : ℤ} (nodes : ∀ b ∈ xs, dyadic b)
    (weights : ∀ b ∈ xs, dyadic (L * weight xs b)) : (D:ℤ) ∣ L := by
  have h (b) : ∃ x, b ∈ xs → dyadic x ∧ (∏ i ∈ range n, (b+(i:ℚ))) = D*x := by
    by_cases e : b ∈ xs
    · obtain ⟨x,hx⟩ := nodeDiv hd odd (nodes b e); exact ⟨x,fun _ => hx⟩
    exact ⟨0,by simp [e]⟩
  choose x hx using h
  obtain ⟨k,z,e⟩ := dySum xs.toFinset (fun b => L*weight xs b*x b) (by
    intro b hb
    have hh := List.mem_toFinset.mp hb
    exact dyMul (weights _ hh) (hx _ hh).1)
  have eq : (2:ℚ)^k*L=D*z := by
    rw [← e,← mul_assoc,mul_sum,← mul_one ((2:ℚ)^k*L),← rising nd len,mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [(hx _ (List.mem_toFinset.mp hb)).2]
    ring
  have dvd : (D:ℤ) ∣ 2^k*L := ⟨z,by exact_mod_cast eq⟩
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_pow] at dvd
  rw [Int.natCast_dvd]
  exact ((Nat.coprime_two_right.mpr odd).pow_right k).dvd_of_dvd_mul_left dvd

/-- The odd part of (r-1)! divides L, stated for each of its odd divisors.
Only the high part of the template and its integrality are needed. -/
theorem templateFactorial {ι : Type} [Fintype ι] {d q m : ℕ}
    (w : Walsh ι xs d) (nd : xs.Nodup) (len : xs.length = n+1)
    {B : Ten ι} {L : ℤ} (nodes : ∀ b ∈ xs, dyadic b)
    (hi : ((2:ℝ)^d*(2:ℝ)^q) • B = ((L:ℝ)*((2:ℝ)^m)^(n+1)) • w.high m)
    (ib : integerRows B) (hd : D ∣ Nat.factorial n) (odd : Odd D) : (D:ℤ) ∣ L := by
  apply factorialDivisor nd len hd odd nodes
  intro b hb
  obtain ⟨z,hz⟩ := projWhole (w.if' b hb) w.ij w.ij ib
  have e := congrArg (proj (w.f b) w.j w.j) hi
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,w.highOne m hb,hz] at e
  refine ⟨m*(n+1)+d*3,2^d*2^q*z,?_⟩
  apply Rat.cast_injective (α:=ℝ)
  push_cast
  rw [pow_add,pow_mul,pow_mul]
  linear_combination -e
end Saving.Template
#print axioms Saving.Template.templateFactorial
end
