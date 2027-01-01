import Std

/-!
The shared coefficient calculation. An element of the truncated
coefficient space of order d+1 is represented by a vector indexed by
Fin (d+1). The operator N acts coefficient by coefficient. Multiplication
by the truncated variable is the right shift with initial zero.
The coefficients of a difference are defined explicitly; no matrix
rank or module-structure theorem is assumed by the recurrence proofs.
-/

namespace Repair

variable {A : Type}

def iter (N : A → A) : Nat → A → A
  | 0, a => a
  | n+1, a => N (iter N n a)

abbrev Vec (A : Type) (d : Nat) := Fin (d+1) → A

def previous (z : A) {d : Nat} (v : Vec A d) (i : Fin (d+1)) : A :=
  if hi : i.val = 0 then z else v ⟨i.val-1, by omega⟩

def difference [Sub A] (N : A → A) (z : A) {d : Nat} (v : Vec A d) : Vec A d :=
  fun i => N (v i) - previous z v i

def satisfies (N : A → A) (z : A) {d : Nat} (v : Vec A d) : Prop :=
  N (v 0) = z ∧ ∀ i : Fin d, N (v i.succ) = v i.castSucc

theorem previous_zero (z : A) {d : Nat} (v : Vec A d) :
    previous z v 0 = z := by simp [previous]

theorem previous_step (z : A) {d : Nat} (v : Vec A d) (i : Fin d) :
    previous z v i.succ = v i.castSucc := by
  simp [previous]
  rfl

/-- The equations in the truncated coefficient quotient are exactly
the initial kernel condition and the successive recurrence equations. -/
theorem kernel_iff [Sub A] (N : A → A) (z : A)
    (hsub : ∀ a b, a-b=z ↔ a=b) {d : Nat} (v : Vec A d) :
    (∀ i, difference N z v i = z) ↔ satisfies N z v := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := (hsub _ _).mp (h 0)
      rw [previous_zero] at h0
      exact h0
    · intro i
      have hs := (hsub _ _).mp (h i.succ)
      rw [previous_step] at hs
      exact hs
  · rintro ⟨hz, hs⟩ i
    apply (hsub _ _).mpr
    by_cases hi : i.val = 0
    · have he : i = 0 := Fin.ext hi
      rw [he, previous_zero]
      exact hz
    · let j : Fin d := ⟨i.val-1, by omega⟩
      have he : i = j.succ := Fin.ext (by simp only [j, Fin.val_succ]; omega)
      rw [he, previous_step]
      exact hs j

def repair (N : A → A) (d : Nat) (a : A) : Vec A d :=
  fun i => iter N (d-i.val) a

theorem repair_last (N : A → A) (d : Nat) (a : A) :
    repair N d a (Fin.last d) = a := by
  simp [repair, iter]

theorem repair_step (N : A → A) (d : Nat) (a : A) (i : Fin d) :
    N (repair N d a i.succ) = repair N d a i.castSucc := by
  have he : d-i.castSucc.val = d-i.succ.val+1 := by simp; omega
  simp only [repair]
  rw [he]
  rfl

theorem repair_first (N : A → A) (d : Nat) (a : A) :
    N (repair N d a 0) = iter N (d+1) a := by
  simp [repair, iter]

theorem repair_satisfies (N : A → A) (z : A) {d : Nat} (a : A) :
    satisfies N z (repair N d a) ↔ iter N (d+1) a = z := by
  unfold satisfies
  rw [repair_first N d a]
  exact and_iff_left (repair_step N d a)

-- Backwards recurrence: for all admissible k, the coordinate that is
-- k places before the end is the k-fold image of the final coordinate.
theorem recurse_from_end (N : A → A) {d : Nat} (v : Vec A d)
    (hs : ∀ i : Fin d, N (v i.succ) = v i.castSucc)
    (k : Nat) (hk : k ≤ d) : v ⟨d-k, by omega⟩ = iter N k (v (Fin.last d)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let j : Fin d := ⟨d-(k+1), by omega⟩
    have he : j.succ = (⟨d-k, by omega⟩ : Fin (d+1)) := Fin.ext (by simp only [j, Fin.val_succ]; omega)
    have hj := hs j
    rw [he, ih (by omega)] at hj
    exact hj.symm

theorem determined (N : A → A) {d : Nat} (v : Vec A d)
    (hs : ∀ i : Fin d, N (v i.succ) = v i.castSucc) :
    v = repair N d (v (Fin.last d)) := by
  funext i
  have ht := recurse_from_end N v hs (d-i.val) (by omega)
  have he : (⟨d-(d-i.val), by omega⟩ : Fin (d+1)) = i := Fin.ext (by simp; omega)
  rw [he] at ht
  exact ht

theorem last_in_kernel (N : A → A) (z : A) {d : Nat} (v : Vec A d)
    (h : satisfies N z v) : iter N (d+1) (v (Fin.last d)) = z := by
  have he := determined N v h.2
  exact (repair_satisfies N z _).mp (he ▸ h)

theorem repair_unique (N : A → A) (z : A) {d : Nat} (v : Vec A d) :
    satisfies N z v ↔
      ∃ a, iter N (d+1) a = z ∧ v=repair N d a ∧
        ∀ b, v=repair N d b → b=a := by
  constructor
  · intro h
    refine ⟨v (Fin.last d), last_in_kernel N z v h, determined N v h.2, ?_⟩
    intro b he
    have hv := congrFun he (Fin.last d)
    rw [repair_last] at hv
    exact hv.symm
  · rintro ⟨a, ha, h, _⟩
    rw [h]
    exact (repair_satisfies N z a).mpr ha

-- The mutually inverse maps between the actual solution type and
-- the kernel of the corresponding power.
def project (N : A → A) (z : A) {d : Nat}
    (v : {v : Vec A d // satisfies N z v}) :
    {a : A // iter N (d+1) a = z} :=
  ⟨v.val (Fin.last d), last_in_kernel N z v.val v.property⟩

def reconstruct (N : A → A) (z : A) {d : Nat}
    (a : {a : A // iter N (d+1) a = z}) :
    {v : Vec A d // satisfies N z v} :=
  ⟨repair N d a.val, (repair_satisfies N z a.val).mpr a.property⟩

theorem project_reconstruct (N : A → A) (z : A) {d : Nat}
    (a : {a : A // iter N (d+1) a = z}) :
    project N z (reconstruct N z a) = a := by
  apply Subtype.ext
  exact repair_last N d a.val

theorem reconstruct_project (N : A → A) (z : A) {d : Nat}
    (v : {v : Vec A d // satisfies N z v}) :
    reconstruct N z (project N z v) = v := by
  apply Subtype.ext
  exact (determined N v.val v.property.2).symm

/-- The inverse preserves any binary operation for which N is a
homomorphism; the statement specializes to addition, and also gives
scalar compatibility after replacing it by a unary operation. -/
theorem iter_bin (N : A → A) (op : A → A → A)
    (h : ∀ a b, N (op a b) = op (N a) (N b)) (k : Nat) (a b : A) :
    iter N k (op a b) = op (iter N k a) (iter N k b) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, ih, h]

theorem repair_bin (N : A → A) (op : A → A → A)
    (h : ∀ a b, N (op a b) = op (N a) (N b)) (d : Nat) (a b : A) :
    repair N d (op a b) = fun i => op (repair N d a i) (repair N d b i) := by
  funext i
  exact iter_bin N op h _ a b

theorem iter_unary (N f : A → A) (h : ∀ a, N (f a) = f (N a)) (k : Nat) (a : A) :
    iter N k (f a) = f (iter N k a) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, ih, h]

theorem repair_unary (N f : A → A) (h : ∀ a, N (f a) = f (N a)) (d : Nat) (a : A) :
    repair N d (f a) = fun i => f (repair N d a i) := by
  funext i
  exact iter_unary N f h _ a

-- Projection to the last coordinate preserves these same operations
-- without requiring any hypothesis about N.
theorem last_bin {d : Nat} (op : A → A → A) (u v : Vec A d) :
    (fun i => op (u i) (v i)) (Fin.last d) =
      op (u (Fin.last d)) (v (Fin.last d)) := rfl

theorem last_unary {d : Nat} (f : A → A) (v : Vec A d) :
    (fun i => f (v i)) (Fin.last d) = f (v (Fin.last d)) := rfl

theorem power_kernel_iff [Sub A] (N : A → A) (z : A) (hsub : ∀ a b, a-b=z ↔ a=b)
    {d : Nat} (v : Vec A d) :
    (∀ i, difference N z v i = z) ↔
      ∃ a, iter N (d+1) a=z ∧ v=repair N d a := by
  rw [kernel_iff N z hsub]
  constructor
  · intro h
    exact ⟨v (Fin.last d), last_in_kernel N z v h, determined N v h.2⟩
  · rintro ⟨a, ha, h⟩
    rw [h]
    exact (repair_satisfies N z a).mpr ha

theorem bin_closed (N : A → A) (z : A) (op : A → A → A)
    (h : ∀ a b, N (op a b)=op (N a) (N b)) (hz : op z z=z)
    {d : Nat} (u v : Vec A d) (hu : satisfies N z u) (hv : satisfies N z v) :
    satisfies N z (fun i => op (u i) (v i)) := by
  constructor
  · simp only [h, hu.1, hv.1, hz]
  · intro i
    simp only [h, hu.2 i, hv.2 i]

theorem unary_closed (N : A → A) (z : A) (f : A → A)
    (h : ∀ a, N (f a)=f (N a)) (hz : f z=z)
    {d : Nat} (v : Vec A d) (hv : satisfies N z v) :
    satisfies N z (fun i => f (v i)) := by
  constructor
  · simp only [h,hv.1,hz]
  · intro i
    simp only [h,hv.2 i]

theorem project_bin_val (N : A → A) (z : A) (op : A → A → A)
    (h : ∀ a b, N (op a b)=op (N a) (N b)) (hz : op z z=z)
    {d : Nat} (u v : {v : Vec A d // satisfies N z v}) :
    (project N z ⟨fun i => op (u.val i) (v.val i),
      bin_closed N z op h hz u.val v.val u.property v.property⟩).val =
      op (project N z u).val (project N z v).val := rfl

theorem project_unary_val (N : A → A) (z : A) (f : A → A)
    (h : ∀ a, N (f a)=f (N a)) (hz : f z=z)
    {d : Nat} (v : {v : Vec A d // satisfies N z v}) :
    (project N z ⟨fun i => f (v.val i), unary_closed N z f h hz v.val v.property⟩).val =
      f (project N z v).val := rfl


/-- Direct maps on the coefficientwise kernel of the displayed
difference operator, not just on the equivalent recurrence type. -/
def deltaProject [Sub A] (N : A → A) (z : A) (hsub : ∀ a b, a-b=z ↔ a=b)
    {d : Nat} (v : {v : Vec A d // ∀ i, difference N z v i=z}) :
    {a : A // iter N (d+1) a=z} :=
  project N z ⟨v.val, (kernel_iff N z hsub v.val).mp v.property⟩

def deltaInverse [Sub A] (N : A → A) (z : A) (hsub : ∀ a b, a-b=z ↔ a=b)
    {d : Nat} (a : {a : A // iter N (d+1) a=z}) :
    {v : Vec A d // ∀ i, difference N z v i=z} :=
  ⟨repair N d a.val, (kernel_iff N z hsub _).mpr
    ((repair_satisfies N z a.val).mpr a.property)⟩

theorem delta_left_inv [Sub A] (N : A → A) (z : A) (hsub : ∀ a b, a-b=z ↔ a=b)
    {d : Nat} (v : {v : Vec A d // ∀ i, difference N z v i=z}) :
    deltaInverse N z hsub (deltaProject N z hsub v) = v := by
  apply Subtype.ext
  exact (determined N v.val ((kernel_iff N z hsub v.val).mp v.property).2).symm

theorem delta_right_inv [Sub A] (N : A → A) (z : A) (hsub : ∀ a b, a-b=z ↔ a=b)
    {d : Nat} (a : {a : A // iter N (d+1) a=z}) :
    deltaProject N z hsub (deltaInverse N z hsub a) = a := by
  apply Subtype.ext
  exact repair_last N d a.val

/-! Numerical inversion at a positive degree monic irreducible.
The identity of the dimensions with the given list sum is the input. -/

def caps (w s : Nat) : List Nat → Int
  | [] => 0
  | l::ls => (w:Int)*min (s:Int) (l:Int) + caps w s ls

def mult (s : Nat) : List Nat → Nat
  | [] => 0
  | l::ls => (if l=s then 1 else 0) + mult s ls

def inward (f : Nat → Int) (s : Nat) : Int := 2*f s - f (s-1) - f (s+1)

theorem caps_zero (w : Nat) (ls : List Nat) : caps w 0 ls = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [caps, Int.natCast_zero, Int.min_eq_left (show (0:Int) ≤ (l:Int) by omega),
      Int.mul_zero, Int.zero_add, ih]

theorem inward_add (f g : Nat → Int) (s : Nat) :
    inward (fun i => f i + g i) s = inward f s + inward g s := by
  simp only [inward]
  omega

theorem cap_inward (w s l : Nat) (hs : 0<s) :
    inward (fun i => (w:Int)*min (i:Int) (l:Int)) s = if l=s then (w:Int) else 0 := by
  have hp : ((s-1:Nat):Int) = (s:Int)-1 := by omega
  have hn : ((s+1:Nat):Int) = (s:Int)+1 := by omega
  simp only [inward]
  rw [hp,hn]
  by_cases hlt : l<s
  · rw [Int.min_eq_right (by omega), Int.min_eq_right (by omega), Int.min_eq_right (by omega)]
    simp [Nat.ne_of_lt hlt]
    omega
  by_cases hgt : s<l
  · rw [Int.min_eq_left (by omega), Int.min_eq_left (by omega), Int.min_eq_left (by omega)]
    simp [Nat.ne_of_gt hgt,Int.mul_sub,Int.mul_add]
    omega
  have he : l=s := by omega
  subst l
  simp [Int.min_self, Int.min_eq_left (show (s:Int)-1 ≤ s by omega),
    Int.min_eq_right (show (s:Int) ≤ (s:Int)+1 by omega), Int.mul_sub]
  omega

/-- This is the numerical inversion over an arbitrary multiset
of primary block lengths; no upper limit on the sizes is needed. -/
theorem invert (w s : Nat) (ls : List Nat) (hs : 0<s) :
    inward (fun i => caps w i ls) s = (w:Int)*mult s ls := by
  induction ls with
  | nil => simp [inward,caps,mult]
  | cons l ls ih =>
    change inward (fun i => (w:Int)*min (i:Int) (l:Int) + caps w i ls) s = _
    rw [inward_add, cap_inward w s l hs, ih]
    simp only [mult, Int.natCast_add, Int.mul_add]
    split <;> simp

theorem absent (s : Nat) (ls : List Nat) (h : s ∉ ls) : mult s ls = 0 := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hn : l ≠ s := by intro he; exact h (he ▸ List.mem_cons_self ..)
    have ht : s ∉ ls := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [mult,hn,ih ht]

/-- Equality of positive-order measurements recovers all
positive primary-length multiplicities. -/
theorem recover (w : Nat) (ls rs : List Nat) (hw : 0<w)
    (hobs : ∀ s, 0<s → caps w s ls = caps w s rs) :
    ∀ s, 0<s → mult s ls = mult s rs := by
  intro s hs
  have he : ∀ i, caps w i ls = caps w i rs := by
    intro i
    by_cases hi : i=0
    · simp [hi,caps_zero]
    · exact hobs i (by omega)
  have hh : (fun i => caps w i ls) = (fun i => caps w i rs) := funext he
  have hd := congrArg (fun f => inward f s) hh
  rw [invert w s ls hs, invert w s rs hs] at hd
  have hn : (w:Int) ≠ 0 := by omega
  exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left hn hd)

/-- If the lists consist of positive lengths, equality of all
positive-order probes determines their entire length distributions. -/
theorem recover_all (w : Nat) (ls rs : List Nat) (hw : 0<w)
    (hl : ∀ l ∈ ls, 0<l) (hr : ∀ l ∈ rs, 0<l)
    (hobs : ∀ s, 0<s → caps w s ls = caps w s rs) :
    ∀ s, mult s ls = mult s rs := by
  intro s
  by_cases hs : 0<s
  · exact recover w ls rs hw hobs s hs
  · rw [absent s ls (fun hm => hs (hl s hm)), absent s rs (fun hm => hs (hr s hm))]

/-- If all primary lengths are bounded by B, probes only up to
B+1 suffice for exact reconstruction. Order zero is known without
measurement. -/
theorem recover_bounded (w B : Nat) (ls rs : List Nat) (hw : 0<w)
    (hl : ∀ l ∈ ls, 0<l ∧ l≤B) (hr : ∀ l ∈ rs, 0<l ∧ l≤B)
    (hobs : ∀ s, 0<s → s≤B+1 → caps w s ls = caps w s rs) :
    ∀ s, mult s ls = mult s rs := by
  intro s
  by_cases hs : 0<s ∧ s≤B
  · have he : ∀ i, i≤B+1 → caps w i ls = caps w i rs := by
      intro i hi
      by_cases hz : i=0
      · simp [hz,caps_zero]
      · exact hobs i (by omega) hi
    have hd : inward (fun i => caps w i ls) s = inward (fun i => caps w i rs) s := by
      simp only [inward]
      rw [he s (by omega), he (s-1) (by omega), he (s+1) (by omega)]
    rw [invert w s ls hs.1,invert w s rs hs.1] at hd
    have hn : (w:Int) ≠ 0 := by omega
    exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left hn hd)
  · rw [absent s ls (fun hm => hs (hl s hm)), absent s rs (fun hm => hs (hr s hm))]

end Repair
#print axioms Repair.previous_zero
#print axioms Repair.previous_step
#print axioms Repair.kernel_iff
#print axioms Repair.repair_last
#print axioms Repair.repair_step
#print axioms Repair.repair_first
#print axioms Repair.repair_satisfies
#print axioms Repair.recurse_from_end
#print axioms Repair.determined
#print axioms Repair.last_in_kernel
#print axioms Repair.repair_unique
#print axioms Repair.project_reconstruct
#print axioms Repair.reconstruct_project
#print axioms Repair.iter_bin
#print axioms Repair.repair_bin
#print axioms Repair.iter_unary
#print axioms Repair.repair_unary
#print axioms Repair.last_bin
#print axioms Repair.last_unary
#print axioms Repair.power_kernel_iff
#print axioms Repair.bin_closed
#print axioms Repair.unary_closed
#print axioms Repair.project_bin_val
#print axioms Repair.project_unary_val
#print axioms Repair.delta_left_inv
#print axioms Repair.delta_right_inv
#print axioms Repair.caps_zero
#print axioms Repair.inward_add
#print axioms Repair.cap_inward
#print axioms Repair.invert
#print axioms Repair.absent
#print axioms Repair.recover
#print axioms Repair.recover_all
#print axioms Repair.recover_bounded
