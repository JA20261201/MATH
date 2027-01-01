import Std

namespace Fisher

/-- Actual finite sums, including all occurrences of the list. -/
def total {I : Type} (xs : List I) (f : I → Int) : Int :=
  (xs.map f).sum

def indicator (v : Bool) : Int := if v then 1 else 0

def dot {J : Type} (positions : List J) (A B : J → Bool) : Int :=
  total positions (fun j => indicator (A j)*indicator (B j))

theorem total_congr {I : Type} (xs : List I) (f g : I → Int)
    (h : ∀ i ∈ xs, f i=g i) : total xs f=total xs g := by
  unfold total
  exact congrArg List.sum (List.map_congr_left h)

theorem total_scale {I : Type} (xs : List I) (f : I → Int) (a : Int) :
    total xs (fun i => a*f i)=a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i rest ih =>
    change a*f i+total rest (fun j => a*f j)=a*(f i+total rest f)
    rw [ih,Int.mul_add]

theorem total_add {I : Type} (xs : List I) (f g : I → Int) :
    total xs (fun i=>f i+g i)=total xs f+total xs g := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    change f i+g i+total rest (fun j => f j+g j)=
      f i+total rest f+(g i+total rest g)
    rw [ih]
    omega

theorem total_zero {I : Type} (xs : List I) : total xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    change (0:Int)+total rest (fun _=>0)=0
    rw [ih]
    omega

theorem total_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → Int) :
    total xs (fun i=>total ys (f i))=total ys (fun j=>total xs (fun i=>f i j)) := by
  induction xs with
  | nil =>
    change 0=total ys (fun _=>0)
    exact (total_zero ys).symm
  | cons i rest ih =>
    change total ys (f i)+total rest (fun s=>total ys (f s))=
      total ys (fun j=>f i j+total rest (fun s=>f s j))
    rw [ih,total_add]

/-- Dot products are exactly the intersection counts of the binary
rows, not independent postulated Gram coefficients. -/
theorem dot_count {J : Type} (positions : List J) (A B : J → Bool) :
    dot positions A B = Int.ofNat (positions.filter (fun j => A j && B j)).length := by
  induction positions with
  | nil => rfl
  | cons j rest ih =>
    change indicator (A j)*indicator (B j)+dot rest A B =
      Int.ofNat ((j::rest).filter (fun j=>A j && B j)).length
    rw [ih]
    cases ha : A j <;> cases hb : B j <;> simp [indicator,ha,hb] <;> omega

theorem dot_size {J : Type} (positions : List J) (A : J → Bool) :
    dot positions A A = Int.ofNat (positions.filter A).length := by
  rw [dot_count]
  simp

/-- The contraction of a genuine weighted relation against one row
is the corresponding weighted sum of exact intersection counts. -/
theorem contract_relation {I J : Type} (family : List I) (positions : List J)
    (A : I → J → Bool) (weight : I → Int) (i : I)
    (hrel : ∀ j ∈ positions, total family (fun k=>weight k*indicator (A k j))=0) :
    total family (fun k=>weight k*dot positions (A i) (A k))=0 := by
  calc
    _ = total family (fun k => total positions
        (fun j => weight k*(indicator (A i j)*indicator (A k j)))) := by
      apply total_congr
      intro k _
      exact (total_scale positions _ _).symm
    _ = total positions (fun j => total family
        (fun k => weight k*(indicator (A i j)*indicator (A k j)))) :=
      total_swap family positions _
    _ = total positions (fun j => indicator (A i j)*
        total family (fun k=>weight k*indicator (A k j))) := by
      apply total_congr
      intro j _
      rw [← total_scale]
      apply total_congr
      intro k _
      simp [Int.mul_left_comm]
    _ = total positions (fun _=>0) := by
      apply total_congr
      intro j hj
      rw [hrel j hj,Int.mul_zero]
    _ = 0 := total_zero positions

/-- A delta contribution in a duplicate-free list occurs once. -/
theorem total_single {I : Type} [DecidableEq I] (xs : List I) (hn : xs.Nodup)
    (i : I) (hi : i∈xs) (v : Int) :
    total xs (fun j => if j=i then v else 0)=v := by
  induction xs with
  | nil => simp at hi
  | cons j rest ih =>
    have hn' := List.nodup_cons.mp hn
    change (if j=i then v else 0)+total rest (fun k=>if k=i then v else 0)=v
    by_cases he : j=i
    · subst j
      have hzero : total rest (fun k=>if k=i then v else 0)=0 := by
        calc
          _ = total rest (fun _ => 0) := by
            apply total_congr
            intro k hk
            have hne : k≠i := fun e => hn'.1 (e ▸ hk)
            simp [hne]
          _ = 0 := total_zero rest
      simp [hzero]
    · have hr : i∈rest := (List.mem_cons.mp hi).resolve_left (Ne.symm he)
      simp [he,ih hn'.2 hr]

theorem square_nonnegative (z : Int) : 0≤z*z := by
  simpa [Int.pow_succ] using Int.sq_nonneg z

theorem square_positive (z : Int) (h : z≠0) : 0<z*z := by
  have hnn := square_nonnegative z
  have hnz : z*z≠0 := fun e => (Int.mul_eq_zero.mp e).elim h h
  omega

theorem total_nonnegative {I : Type} (xs : List I) (f : I → Int)
    (h : ∀ i ∈ xs, 0≤f i) : 0≤total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i rest ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    change 0≤f i+total rest f
    omega

theorem entry_le_total {I : Type} (xs : List I) (f : I → Int)
    (h : ∀ i ∈ xs, 0≤f i) (i : I) (hi : i∈xs) :
    f i≤total xs f := by
  induction xs with
  | nil => simp at hi
  | cons j rest ih =>
    have hj := h j (by simp)
    have ht : ∀ k ∈ rest, 0≤f k := fun k hk => h k (by simp [hk])
    change f i≤f j+total rest f
    rcases List.mem_cons.mp hi with he | hr
    · subst j
      have H := total_nonnegative rest f ht
      omega
    · have H := ih ht hr
      omega

/-- Exact Gram row of a family with common off-diagonal intersection.
The term (size-c) is the strictly positive excess on its own diagonal. -/
theorem gram_row {I J : Type} [DecidableEq I]
    (family : List I) (hf : family.Nodup) (positions : List J)
    (A : I → J → Bool) (c : Nat) (weight : I → Int) (i : I) (hi : i∈family)
    (hinter : ∀ i ∈ family, ∀ j ∈ family, i≠j →
      (positions.filter (fun p=>A i p && A j p)).length=c) :
    total family (fun k=>weight k*dot positions (A i) (A k)) =
      Int.ofNat c*total family weight+
        (Int.ofNat (positions.filter (A i)).length-Int.ofNat c)*weight i := by
  let d : Int := Int.ofNat (positions.filter (A i)).length-Int.ofNat c
  have he : total family (fun k=>weight k*dot positions (A i) (A k)) =
      total family (fun k=>Int.ofNat c*weight k+(if k=i then d*weight i else 0)) := by
    apply total_congr
    intro k hk
    by_cases he : k=i
    · subst k
      rw [dot_size]
      dsimp [d]
      grind
    · rw [dot_count,hinter i hi k hk (Ne.symm he)]
      simp [he,Int.mul_comm]
  rw [he,total_add,total_scale,total_single family hf i hi (d*weight i)]

/-- Fisher/Gram linear independence for finite binary rows of equal
pairwise intersection c and strictly larger individual sizes.
This is an actual integer linear relation, tested at all positions. -/
theorem linear_independent {I J : Type} [DecidableEq I]
    (family : List I) (hf : family.Nodup) (positions : List J)
    (A : I → J → Bool) (c : Nat)
    (hsize : ∀ i ∈ family, c<(positions.filter (A i)).length)
    (hinter : ∀ i ∈ family, ∀ j ∈ family, i≠j →
      (positions.filter (fun p=>A i p && A j p)).length=c)
    (weight : I → Int)
    (hrel : ∀ j ∈ positions, total family (fun i=>weight i*indicator (A i j))=0) :
    ∀ i ∈ family, weight i=0 := by
  let S := total family weight
  let d := fun i => Int.ofNat (positions.filter (A i)).length-Int.ofNat c
  have hrow (i : I) (hi : i ∈ family) : Int.ofNat c*S+d i*weight i=0 := by
    have hc := contract_relation family positions A weight i hrel
    rw [gram_row family hf positions A c weight i hi hinter] at hc
    exact hc
  let err := fun i => d i*(weight i*weight i)
  -- Multiply each contracted row by its own weight and sum. This is
  -- the Gram identity c*S² + Σ_i (size_i−c)*weight_i² = 0.
  have hterm : ∀ i ∈ family, (Int.ofNat c*S)*weight i+err i=0 := by
    intro i hi
    have h := congrArg (fun z:Int=>z*weight i) (hrow i hi)
    dsimp [err]
    simp only [Int.add_mul,Int.zero_mul,Int.mul_assoc] at h
    change Int.ofNat c*S*weight i+d i*(weight i*weight i)=0
    rw [Int.mul_assoc]
    exact h
  have hg : Int.ofNat c*(S*S)+total family err=0 := by
    have H := total_congr family (fun i=>(Int.ofNat c*S)*weight i+err i)
      (fun _=>0) hterm
    rw [total_add,total_scale,total_zero] at H
    change (Int.ofNat c*S)*S+total family err=0 at H
    rwa [Int.mul_assoc] at H
  have hd (i : I) (hi : i ∈ family) : 0<d i := by
    have h := Int.ofNat_lt.mpr (hsize i hi)
    dsimp [d]
    omega
  have herr : ∀ i ∈ family, 0≤err i := by
    intro i hi
    exact Int.mul_nonneg (Int.le_of_lt (hd i hi)) (square_nonnegative (weight i))
  have hbase : 0≤Int.ofNat c*(S*S) := Int.mul_nonneg (Int.natCast_nonneg c) (square_nonnegative S)
  have htotal := total_nonnegative family err herr
  have hz : total family err=0 := Int.le_antisymm (by
    calc
      total family err ≤ Int.ofNat c*(S*S)+total family err := Int.le_add_of_nonneg_left hbase
      _ = 0 := hg) htotal
  intro i hi
  by_cases he : weight i=0
  · exact he
  · have hp : 0<err i := Int.mul_pos (hd i hi) (square_positive (weight i) he)
    have hm := entry_le_total family err herr i hi
    omega

#print axioms Fisher.total_congr
#print axioms Fisher.total_scale
#print axioms Fisher.total_add
#print axioms Fisher.total_zero
#print axioms Fisher.total_swap
#print axioms Fisher.dot_count
#print axioms Fisher.dot_size
#print axioms Fisher.contract_relation
#print axioms Fisher.total_single
#print axioms Fisher.square_nonnegative
#print axioms Fisher.square_positive
#print axioms Fisher.total_nonnegative
#print axioms Fisher.entry_le_total
#print axioms Fisher.gram_row
#print axioms Fisher.linear_independent

end Fisher
