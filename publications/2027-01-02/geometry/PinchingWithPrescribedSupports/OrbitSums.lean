import Std

/-!
# Stabilizer averaging and elimination of a weighted orbit relation

A finite family of points z_i in an abelian group has total sum zero.
For each i we are supplied a list of permutations fixing i, with each
ordered off-diagonal pair (j,k) (both distinct from i) occurring exactly
lambda_i > 0 times in the evaluation sigma(j)=k. All these permutations
give the same weighted relation with integer weights w_i.

We derive the histogram/sum identities, the stabilizer cardinality,
the averaged integer-multiple relation, and constancy of all weights
under the stated no-nonzero-multiple hypothesis. The common relation
then has value zero. This is the finite algebra of the stabilizer
averaging argument, not a formalization of the geometric monodromy,
Picard groups, or existence of a family of zero divisors.
-/
namespace OrbitSums

structure ZModule (A : Type) where
  zero : A
  add : A → A → A
  smul : Int → A → A
  addAssoc : ∀ a b c, add (add a b) c = add a (add b c)
  addComm : ∀ a b, add a b = add b a
  zeroAdd : ∀ a, add zero a = a
  addZero : ∀ a, add a zero = a
  addRightCancel : ∀ a b c, add a c = add b c → a = b
  addSmul : ∀ m n a, smul (m+n) a = add (smul m a) (smul n a)
  mulSmul : ∀ m n a, smul (m*n) a = smul m (smul n a)
  smulAdd : ∀ m a b, smul m (add a b) = add (smul m a) (smul m b)
  smulZero : ∀ m, smul m zero = zero
  zeroSmul : ∀ a, smul 0 a = zero
  oneSmul : ∀ a, smul 1 a = a

def ints : ZModule Int where
  zero := 0
  add := (· + ·)
  smul := (· * ·)
  addAssoc := Int.add_assoc
  addComm := Int.add_comm
  zeroAdd := Int.zero_add
  addZero := Int.add_zero
  addRightCancel := by intro a b c h; omega
  addSmul := Int.add_mul
  mulSmul := Int.mul_assoc
  smulAdd := Int.mul_add
  smulZero := Int.mul_zero
  zeroSmul := Int.zero_mul
  oneSmul := Int.one_mul

def sumOver {A I : Type} (M : ZModule A) : List I → (I → A) → A
  | [], _ => M.zero
  | i::xs, f => M.add (f i) (sumOver M xs f)

def intSum {I : Type} (xs : List I) (f : I → Int) : Int := sumOver ints xs f

theorem sum_congr_mem {A I : Type} (M : ZModule A) (xs : List I)
    (f g : I → A) (h : ∀ i, i ∈ xs → f i = g i) :
    sumOver M xs f = sumOver M xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change M.add (f i) (sumOver M xs f) = M.add (g i) (sumOver M xs g)
    rw [h i (by simp), ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

theorem sum_zero {A I : Type} (M : ZModule A) (xs : List I)
    (f : I → A) (h : ∀ i, i ∈ xs → f i = M.zero) :
    sumOver M xs f = M.zero := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change M.add (f i) (sumOver M xs f) = M.zero
    rw [h i (by simp), ih (fun j hj => h j (List.mem_cons_of_mem i hj)), M.zeroAdd]

theorem sum_single {A I : Type} (M : ZModule A) (xs : List I) (f : I → A) (j : I)
    (hm : j ∈ xs) (hn : xs.Nodup) (hz : ∀ i, i ≠ j → f i = M.zero) :
    sumOver M xs f = f j := by
  induction xs with
  | nil => simp at hm
  | cons i xs ih =>
    have hnd := List.nodup_cons.mp hn
    by_cases hij : i = j
    · subst i
      have ht : sumOver M xs f = M.zero := by
        apply sum_zero
        intro k hk
        apply hz
        intro he
        subst k
        exact hnd.1 hk
      change M.add (f j) (sumOver M xs f) = f j
      rw [ht, M.addZero]
    · have hm' : j ∈ xs := by
        rcases List.mem_cons.mp hm with he | he
        · exact False.elim (hij he.symm)
        · exact he
      change M.add (f i) (sumOver M xs f) = f j
      rw [hz i hij, ih hm' hnd.2, M.zeroAdd]

theorem add_reorder {A : Type} (M : ZModule A) (a b c d : A) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  calc
    _ = M.add a (M.add b (M.add c d)) := M.addAssoc _ _ _
    _ = M.add a (M.add (M.add b c) d) := by rw [M.addAssoc b c d]
    _ = M.add a (M.add (M.add c b) d) := by rw [M.addComm b c]
    _ = M.add a (M.add c (M.add b d)) := by rw [M.addAssoc c b d]
    _ = _ := (M.addAssoc _ _ _).symm

theorem sum_add {A I : Type} (M : ZModule A) (xs : List I) (f g : I → A) :
    sumOver M xs (fun i => M.add (f i) (g i)) =
      M.add (sumOver M xs f) (sumOver M xs g) := by
  induction xs with
  | nil => exact (M.zeroAdd M.zero).symm
  | cons i xs ih =>
    change M.add (M.add (f i) (g i)) (sumOver M xs (fun j => M.add (f j) (g j))) =
      M.add (M.add (f i) (sumOver M xs f)) (M.add (g i) (sumOver M xs g))
    rw [ih, add_reorder]

theorem smul_sum {A I : Type} (M : ZModule A) (xs : List I) (k : Int) (f : I → A) :
    M.smul k (sumOver M xs f) = sumOver M xs (fun i => M.smul k (f i)) := by
  induction xs with
  | nil => exact M.smulZero k
  | cons i xs ih =>
    change M.smul k (M.add (f i) (sumOver M xs f)) =
      M.add (M.smul k (f i)) (sumOver M xs (fun j => M.smul k (f j)))
    rw [M.smulAdd, ih]

theorem sum_smul_coeff {A I : Type} (M : ZModule A) (xs : List I) (f : I → Int) (a : A) :
    M.smul (intSum xs f) a = sumOver M xs (fun i => M.smul (f i) a) := by
  induction xs with
  | nil => exact M.zeroSmul a
  | cons i xs ih =>
    change M.smul (f i + intSum xs f) a =
      M.add (M.smul (f i) a) (sumOver M xs (fun j => M.smul (f j) a))
    rw [M.addSmul, ih]

theorem intSum_const_one {I : Type} (xs : List I) :
    intSum xs (fun _ => 1) = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change 1 + intSum xs (fun _ => 1) = (xs.length + 1 : Nat)
    rw [ih, Int.natCast_add]
    omega

theorem sum_const {A I : Type} (M : ZModule A) (xs : List I) (a : A) :
    sumOver M xs (fun _ => a) = M.smul (xs.length : Int) a := by
  have h := sum_smul_coeff M xs (fun _ => 1) a
  rw [intSum_const_one] at h
  have he : (fun _ : I => M.smul 1 a) = (fun _ => a) := by
    funext i
    exact M.oneSmul a
  rw [he] at h
  exact h.symm

theorem sum_swap {A I J : Type} (M : ZModule A) (xs : List I) (ys : List J)
    (f : I → J → A) :
    sumOver M xs (fun i => sumOver M ys (f i)) =
      sumOver M ys (fun j => sumOver M xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sum_zero M ys (fun _ => M.zero) (fun _ _ => rfl)).symm
  | cons i xs ih =>
    change M.add (sumOver M ys (f i)) (sumOver M xs (fun k => sumOver M ys (f k))) =
      sumOver M ys (fun j => M.add (f i j) (sumOver M xs (fun k => f k j)))
    rw [ih, sum_add]

theorem sum_map {A I J : Type} (M : ZModule A) (xs : List I) (f : I → J) (g : J → A) :
    sumOver M (xs.map f) g = sumOver M xs (fun i => g (f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change M.add (g (f i)) (sumOver M (xs.map f) g) =
      M.add (g (f i)) (sumOver M xs (fun j => g (f j)))
    rw [ih]

theorem sum_perm {A I : Type} (M : ZModule A) {xs ys : List I}
    (h : xs.Perm ys) (f : I → A) : sumOver M xs f = sumOver M ys f := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [sumOver, ih]
  | swap i j xs => simp only [sumOver]; rw [← M.addAssoc, M.addComm (f j) (f i), M.addAssoc]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

/-- Split off one index of a duplicate-free complete list. -/
theorem sum_split_at {A I : Type} [DecidableEq I]
    (M : ZModule A) (xs : List I) (f : I → A) (j : I)
    (hm : j ∈ xs) (hn : xs.Nodup) :
    M.add (sumOver M xs (fun i => if i = j then M.zero else f i)) (f j) =
      sumOver M xs f := by
  let r : I → A := fun i => if i = j then M.zero else f i
  let s : I → A := fun i => if i = j then f i else M.zero
  have he : f = (fun i => M.add (r i) (s i)) := by
    funext i
    by_cases hij : i = j
    · simp only [r, s, ite_eq_left hij, M.zeroAdd]
    · simp only [r, s, ite_eq_right hij, M.addZero]
  have hs : sumOver M xs s = f j := by
    rw [sum_single M xs s j hm hn]
    · simp [s]
    · intro i hi
      simp [s, hi]
  calc
    _ = M.add (sumOver M xs r) (sumOver M xs s) := by rw [hs]
    _ = sumOver M xs (fun i => M.add (r i) (s i)) := (sum_add M xs r s).symm
    _ = _ := by rw [← he]

theorem intSum_exclude {I : Type} [DecidableEq I] (xs : List I)
    (f : I → Int) (j : I) (hm : j ∈ xs) (hn : xs.Nodup) :
    intSum xs (fun i => if i = j then 0 else f i) = intSum xs f - f j := by
  have h := sum_split_at ints xs f j hm hn
  change intSum xs (fun i => if i=j then 0 else f i) + f j = intSum xs f at h
  omega

/-- The sum of all except j is minus z_j when the full sum is zero. -/
theorem sum_except_negative {A I : Type} [DecidableEq I] (M : ZModule A)
    (xs : List I) (z : I → A) (j : I) (hm : j ∈ xs) (hn : xs.Nodup)
    (hzero : sumOver M xs z = M.zero) :
    sumOver M xs (fun i => if i = j then M.zero else z i) = M.smul (-1) (z j) := by
  have h := (sum_split_at M xs z j hm hn).trans hzero
  have hneg : M.add (M.smul (-1) (z j)) (z j) = M.zero := by
    calc
      _ = M.add (M.smul (-1) (z j)) (M.smul 1 (z j)) := by rw [M.oneSmul]
      _ = M.smul ((-1 : Int)+1) (z j) := (M.addSmul _ _ _).symm
      _ = M.zero := M.zeroSmul _
  exact M.addRightCancel _ _ _ (h.trans hneg.symm)

/-! The weighted histogram lemma is proved here, rather than supplied
as a uniform-average assumption. -/
def fiberCount {A I : Type} [DecidableEq I] : List A → (A → I) → I → Int
  | [], _, _ => 0
  | a::xs, f, k => (if f a = k then 1 else 0) + fiberCount xs f k

theorem histogram_sum {A I B : Type} [DecidableEq I]
    (M : ZModule B) (xs : List A) (is : List I) (full : ∀ i, i ∈ is) (hn : is.Nodup)
    (f : A → I) (z : I → B) :
    sumOver M xs (fun a => z (f a)) =
      sumOver M is (fun k => M.smul (fiberCount xs f k) (z k)) := by
  induction xs with
  | nil =>
    change M.zero = sumOver M is (fun k => M.smul 0 (z k))
    symm
    apply sum_zero
    intro k hk
    exact M.zeroSmul _
  | cons a xs ih =>
    have hdelta : sumOver M is (fun k => M.smul (if f a = k then 1 else 0) (z k)) =
        z (f a) := by
      rw [sum_single M is _ (f a) (full (f a)) hn]
      · simp [M.oneSmul]
      · intro k hk
        have hne : f a ≠ k := fun h => hk h.symm
        rw [ite_eq_right hne, M.zeroSmul]
    change M.add (z (f a)) (sumOver M xs (fun a => z (f a))) =
      sumOver M is (fun k => M.smul ((if f a = k then 1 else 0) + fiberCount xs f k) (z k))
    rw [ih]
    have he : (fun k => M.smul ((if f a = k then 1 else 0) + fiberCount xs f k) (z k)) =
        (fun k => M.add (M.smul (if f a = k then 1 else 0) (z k))
          (M.smul (fiberCount xs f k) (z k))) := by
      funext k
      exact M.addSmul _ _ _
    rw [he, sum_add, hdelta]

theorem total_fiberCount {A I : Type} [DecidableEq I]
    (xs : List A) (is : List I) (full : ∀ i, i ∈ is) (hn : is.Nodup) (f : A → I) :
    intSum is (fiberCount xs f) = (xs.length : Int) := by
  have h := histogram_sum ints xs is full hn f (fun _ => (1 : Int))
  change intSum xs (fun _ => 1) = intSum is (fun k => fiberCount xs f k * 1) at h
  simp only [intSum_const_one, Int.mul_one] at h
  exact h.symm

theorem fiberCount_zero {A I : Type} [DecidableEq I]
    (xs : List A) (f : A → I) (k : I) (h : ∀ a, a ∈ xs → f a ≠ k) :
    fiberCount xs f k = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (if f a = k then 1 else 0) + fiberCount xs f k = 0
    rw [ite_eq_right (h a (by simp)), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]
    decide

/-! Data satisfied by a finite stabilizer in a doubly transitive
permutation group. The list/fiber-count formulation permits repeated
permutations as long as the stated uniform positive multiplicity holds. -/
structure Stabilizers (n : Nat) where
  sts : Fin n → List (Fin n → Fin n)
  lambda : Fin n → Int
  lambda_pos : ∀ i, 0 < lambda i
  fixes : ∀ i s, s ∈ sts i → s i = i
  inj : ∀ i s, s ∈ sts i → Function.Injective s
  perm : ∀ i s, s ∈ sts i → ((List.finRange n).map s).Perm (List.finRange n)
  uniform : ∀ i j k, j ≠ i → k ≠ i →
    fiberCount (sts i) (fun s => s j) k = lambda i

theorem exists_other (n : Nat) (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases hi : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro he
    have hv := congrArg Fin.val he
    change 1 = i.val at hv
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro he
    exact hi (congrArg Fin.val he).symm

theorem off_fiber_counts {n : Nat} (S : Stabilizers n) (i j : Fin n) (hj : j ≠ i) :
    fiberCount (S.sts i) (fun s => s j) =
      (fun k => if k=i then 0 else S.lambda i) := by
  funext k
  by_cases hk : k=i
  · subst k
    rw [ite_eq_left rfl]
    apply fiberCount_zero
    intro s hs he
    have he' : s j = s i := he.trans (S.fixes i s hs).symm
    exact hj (S.inj i s hs he')
  · rw [ite_eq_right hk, S.uniform i j k hj hk]

/-- The stabilizer cardinality follows from the pair-count hypothesis;
it is not an extra input to the averaging calculation. -/
theorem stabilizer_size {n : Nat} (hn : 2 ≤ n) (S : Stabilizers n) (i : Fin n) :
    ((S.sts i).length : Int) = S.lambda i * ((n : Int) - 1) := by
  obtain ⟨j, hj⟩ := exists_other n hn i
  have ht := total_fiberCount (S.sts i) (List.finRange n) List.mem_finRange
    (List.nodup_finRange n) (fun s => s j)
  rw [off_fiber_counts S i j hj] at ht
  have hex := intSum_exclude (List.finRange n) (fun _ => S.lambda i) i
    (List.mem_finRange i) (List.nodup_finRange n)
  have hconst : intSum (List.finRange n) (fun _ => S.lambda i) = (n : Int) * S.lambda i := by
    have he := sum_const ints (List.finRange n) (S.lambda i)
    change intSum (List.finRange n) (fun _ => S.lambda i) =
      ((List.finRange n).length : Int) * S.lambda i at he
    simpa only [List.length_finRange] using he
  rw [hconst] at hex
  calc
    _ = intSum (List.finRange n) (fun k => if k=i then 0 else S.lambda i) := ht.symm
    _ = (n : Int) * S.lambda i - S.lambda i := hex
    _ = S.lambda i * ((n : Int)-1) := by rw [Int.mul_sub, Int.mul_one, Int.mul_comm (S.lambda i) (n : Int)]

theorem fixed_orbit_sum {A : Type} {n : Nat} (M : ZModule A)
    (S : Stabilizers n) (z : Fin n → A) (i : Fin n) :
    sumOver M (S.sts i) (fun s => z (s i)) = M.smul ((S.sts i).length : Int) (z i) := by
  calc
    _ = sumOver M (S.sts i) (fun _ => z i) := by
      apply sum_congr_mem
      intro s hs
      rw [S.fixes i s hs]
    _ = _ := sum_const M _ _

theorem off_orbit_sum {A : Type} {n : Nat} (M : ZModule A)
    (S : Stabilizers n) (z : Fin n → A)
    (hzero : sumOver M (List.finRange n) z = M.zero) (i j : Fin n) (hj : j ≠ i) :
    sumOver M (S.sts i) (fun s => z (s j)) =
      M.smul (S.lambda i) (M.smul (-1) (z i)) := by
  rw [histogram_sum M (S.sts i) (List.finRange n) List.mem_finRange
    (List.nodup_finRange n) (fun s => s j) z, off_fiber_counts S i j hj]
  have he : (fun k => M.smul (if k=i then 0 else S.lambda i) (z k)) =
      (fun k => M.smul (S.lambda i) (if k=i then M.zero else z k)) := by
    funext k
    by_cases hk : k=i
    · rw [ite_eq_left hk, ite_eq_left hk, M.zeroSmul, M.smulZero]
    · rw [ite_eq_right hk, ite_eq_right hk]
  rw [he, ← smul_sum M, sum_except_negative M (List.finRange n) z i
    (List.mem_finRange i) (List.nodup_finRange n) hzero]

/-- The averaged coefficient at a chosen index. -/
def avgCoeff {n : Nat} (S : Stabilizers n) (w : Fin n → Int) (i j : Fin n) : Int :=
  if j=i then w j * ((S.sts i).length : Int)
  else w j * (S.lambda i * (-1))

theorem avg_coeff_sum {n : Nat} (hn : 2 ≤ n) (S : Stabilizers n)
    (w : Fin n → Int) (i : Fin n) :
    intSum (List.finRange n) (avgCoeff S w i) =
      S.lambda i * ((n : Int) * w i - intSum (List.finRange n) w) := by
  let is := List.finRange n
  let m := (S.sts i).length
  let lam := S.lambda i
  let total := intSum is w
  have hs := intSum_exclude is (avgCoeff S w i) i (List.mem_finRange i) (List.nodup_finRange n)
  have hfun : (fun j => if j=i then 0 else avgCoeff S w i j) =
      (fun j => (-lam) * (if j=i then 0 else w j)) := by
    funext j
    by_cases hj : j=i
    · rw [ite_eq_left hj, ite_eq_left hj, Int.mul_zero]
    · rw [ite_eq_right hj, ite_eq_right hj]
      unfold avgCoeff
      rw [ite_eq_right hj]
      change w j * (lam * (-1)) = (-lam) * w j
      rw [Int.mul_comm (w j), Int.mul_neg]
      simp
  rw [hfun] at hs
  have hscale : intSum is (fun j => (-lam) * (if j=i then 0 else w j)) =
      (-lam) * intSum is (fun j => if j=i then 0 else w j) :=
    (smul_sum ints is (-lam) (fun j => if j=i then 0 else w j)).symm
  rw [hscale, intSum_exclude is w i (List.mem_finRange i) (List.nodup_finRange n)] at hs
  have hi : avgCoeff S w i i = w i * (m : Int) := by simp [avgCoeff, m]
  rw [hi] at hs
  have hsum : intSum is (avgCoeff S w i) = w i * (m : Int) + (-lam) * (total - w i) := by
    change (-lam) * (total - w i) = intSum is (avgCoeff S w i) - w i * (m : Int) at hs
    omega
  have hm : (m : Int) = lam * ((n : Int)-1) := stabilizer_size hn S i
  rw [hm] at hsum
  change intSum is (avgCoeff S w i) = lam * ((n : Int)*w i-total)
  rw [hsum]
  calc
    _ = lam * (w i * ((n : Int)-1)) - lam * (total - w i) := by
      rw [← Int.mul_assoc (w i) lam, Int.mul_comm (w i) lam, Int.mul_assoc lam (w i),
        Int.neg_mul]
      omega
    _ = lam * (w i * ((n : Int)-1) - (total - w i)) := (Int.mul_sub _ _ _).symm
    _ = _ := by
      congr 1
      rw [Int.mul_sub, Int.mul_one, Int.mul_comm (w i) (n : Int)]
      omega

/-- Core averaged weighted relation: no weighted sum conclusion is an
input. We sum the original relations, exchange the two finite sums,
then apply the histogram and cardinality identities above. -/
theorem averaged_relation {A : Type} {n : Nat} (hn : 2 ≤ n) (M : ZModule A)
    (S : Stabilizers n) (z : Fin n → A) (w : Fin n → Int) (v : A)
    (hzero : sumOver M (List.finRange n) z = M.zero)
    (hrel : ∀ i s, s ∈ S.sts i →
      sumOver M (List.finRange n) (fun j => M.smul (w j) (z (s j))) = v)
    (i : Fin n) :
    M.smul (S.lambda i * ((n : Int) * w i - intSum (List.finRange n) w)) (z i) =
      M.smul ((S.sts i).length : Int) v := by
  let is := List.finRange n
  let ss := S.sts i
  have havg : sumOver M ss (fun s => sumOver M is (fun j => M.smul (w j) (z (s j)))) =
      M.smul (ss.length : Int) v := by
    calc
      _ = sumOver M ss (fun _ => v) := sum_congr_mem M ss _ _ (hrel i)
      _ = _ := sum_const M ss v
  have hrow : ∀ j : Fin n,
      sumOver M ss (fun s => M.smul (w j) (z (s j))) =
        M.smul (avgCoeff S w i j) (z i) := by
    intro j
    rw [← smul_sum M]
    by_cases hj : j=i
    · subst j
      rw [fixed_orbit_sum M S z i, ← M.mulSmul]
      simp [avgCoeff]
    · rw [off_orbit_sum M S z hzero i j hj, ← M.mulSmul, ← M.mulSmul]
      unfold avgCoeff
      rw [ite_eq_right hj, Int.mul_assoc]
  calc
    _ = M.smul (intSum is (avgCoeff S w i)) (z i) := by rw [avg_coeff_sum hn S w i]
    _ = sumOver M is (fun j => M.smul (avgCoeff S w i j) (z i)) := sum_smul_coeff M is _ _
    _ = sumOver M is (fun j => sumOver M ss (fun s => M.smul (w j) (z (s j)))) := by
      apply sum_congr_mem
      intro j hj
      exact (hrow j).symm
    _ = sumOver M ss (fun s => sumOver M is (fun j => M.smul (w j) (z (s j)))) :=
      (sum_swap M ss is (fun s j => M.smul (w j) (z (s j)))).symm
    _ = _ := havg

/-- The intended elimination theorem: a nonzero integer multiple of
z_i cannot be any integer multiple of v. The averaged relation therefore
forces all weights equal; any surviving permutation relation gives v=0. -/
theorem weights_constant_and_value_zero {A : Type} {n : Nat}
    (hn : 2 ≤ n) (M : ZModule A) (S : Stabilizers n)
    (z : Fin n → A) (w : Fin n → Int) (v : A)
    (hzero : sumOver M (List.finRange n) z = M.zero)
    (hrel : ∀ i s, s ∈ S.sts i →
      sumOver M (List.finRange n) (fun j => M.smul (w j) (z (s j))) = v)
    (hind : ∀ i (a b : Int), M.smul a (z i) = M.smul b v → a = 0) :
    (∀ i j, w i = w j) ∧ v = M.zero := by
  let is := List.finRange n
  let total := intSum is w
  have hin : 0 < (n : Int) := by omega
  have hcoeff : ∀ i, (n : Int) * w i = total := by
    intro i
    have he := averaged_relation hn M S z w v hzero hrel i
    have hprod := hind i _ _ he
    rcases Int.mul_eq_zero.mp hprod with hbad | hz
    · have hp := S.lambda_pos i
      omega
    · change (n : Int) * w i - total = 0 at hz
      omega
  have hconst : ∀ i j, w i = w j := by
    intro i j
    have he : (n : Int) * (w i - w j) = 0 := by
      rw [Int.mul_sub, hcoeff i, hcoeff j]
      omega
    rcases Int.mul_eq_zero.mp he with hbad | hz
    · omega
    · omega
  refine ⟨hconst, ?_⟩
  let i : Fin n := ⟨0, by omega⟩
  have hsize := stabilizer_size hn S i
  have hne : S.sts i ≠ [] := by
    intro he
    rw [he] at hsize
    have hlam := S.lambda_pos i
    have hnp : 0 < (n : Int)-1 := by omega
    have hp : 0 < S.lambda i * ((n : Int)-1) := Int.mul_pos hlam hnp
    simp at hsize
    omega
  cases hlist : S.sts i with
  | nil => exact False.elim (hne hlist)
  | cons s ss =>
    have hs : s ∈ S.sts i := by rw [hlist]; simp
    have hr := hrel i s hs
    have hfun : (fun j => M.smul (w j) (z (s j))) =
        (fun j => M.smul (w i) (z (s j))) := by
      funext j
      rw [hconst j i]
    rw [hfun, ← smul_sum M, ← sum_map M is s z] at hr
    rw [sum_perm M (S.perm i s hs) z, hzero, M.smulZero] at hr
    exact hr.symm

#print axioms OrbitSums.sum_split_at
#print axioms OrbitSums.sum_except_negative
#print axioms OrbitSums.histogram_sum
#print axioms OrbitSums.total_fiberCount
#print axioms OrbitSums.off_fiber_counts
#print axioms OrbitSums.stabilizer_size
#print axioms OrbitSums.fixed_orbit_sum
#print axioms OrbitSums.off_orbit_sum
#print axioms OrbitSums.avg_coeff_sum
#print axioms OrbitSums.averaged_relation
#print axioms OrbitSums.weights_constant_and_value_zero

end OrbitSums
