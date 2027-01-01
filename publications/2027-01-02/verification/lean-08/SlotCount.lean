import Std

/-!
Scalar-allocation counting core of Hexagon 2612.13386v1, equation
(eq:count) in main.tex. For every slot, m scalar vectors are given and
each claimed coordinate axis has an actual coefficient expansion.
The span bound is proved by elimination of a generator and a pivot
coordinate, not assumed as a dimension theorem. Then double counting
gives n*a ≤ k*m and the specialized geometric width bound.

The geometric/ordinary contraction proof supplying the incidences,
the DVR saturated scalar lattice, and the remaining strict upper
bound are outside this file.
-/
namespace SlotCount
open Lean.Grind
variable {F : Type} [Field F]

abbrev Vec (F : Type) (n : Nat) := Fin n → F

/-- Integer indices address the coefficients of a finite list of
generators. Only coefficients within the list are used. -/
def combine {n : Nat} : List (Vec F n) → (Nat → F) → Fin n → F
  | [],_,_ => 0
  | u::us,a,c => a 0 * u c + combine us (fun i => a (i+1)) c

def axis {n : Nat} (h c : Fin n) : F := if c=h then 1 else 0

/-- An expansion need only match the axis on the selected coordinates.
This weakening allows unused coordinates to be discarded during elimination. -/
def SpansOn {n : Nat} (us : List (Vec F n)) (S : List (Fin n)) : Prop :=
  ∀ h∈S, ∃ a : Nat → F, ∀ c∈S, combine us a c=axis h c

def eliminate {n : Nat} (u : Vec F n) (p : Fin n) (v : Vec F n) : Vec F n :=
  fun c => v c-(v p/u p)*u c

/-- The explicit row operation adjusts a combination by the same
multiple of u. This is proved for arbitrary lists and coefficients. -/
theorem combine_eliminate {n : Nat} (u : Vec F n) (p c : Fin n)
    (us : List (Vec F n)) (a : Nat → F) :
    combine (us.map (eliminate u p)) a c =
      combine us a c - (combine us a p/u p)*u c := by
  induction us generalizing a with
  | nil => simp only [List.map_nil,combine,Field.div_eq_mul_inv]; grind
  | cons v vs ih =>
    simp only [List.map_cons,combine,eliminate,ih,Field.div_eq_mul_inv]
    grind

/-- When a vector has zero pivot coordinate, its old expansion equals
an expansion using only the remaining, modified generators. -/
theorem eliminate_head {n : Nat} (u : Vec F n) (p c : Fin n)
    (us : List (Vec F n)) (a : Nat → F)
    (hp : u p≠0) (hz : combine (u::us) a p=0) :
    combine (us.map (eliminate u p)) (fun i => a (i+1)) c =
      combine (u::us) a c := by
  rw [combine_eliminate]
  change a 0*u p + combine us (fun i => a (i+1)) p=0 at hz
  have ht : combine us (fun i => a (i+1)) p= -(a 0*u p) := by grind
  rw [ht]
  have hd : (-(a 0*u p))/u p = -(a 0) := by
    have hinv := Field.mul_inv_cancel hp
    rw [Field.div_eq_mul_inv]
    grind
  rw [hd]
  change combine us (fun i => a (i+1)) c - (-(a 0))*u c =
    a 0*u c + combine us (fun i => a (i+1)) c
  grind

/-- Main span lemma, without any external dimension assumption.
If a list of distinct coordinate axes admits expansions on its own
coordinates using m generator vectors, the list has length at most m.
At every induction step either the head generator vanishes on all
selected coordinates, or a pivot coordinate and that generator are
removed together. -/
theorem spansOn_length {n : Nat} (us : List (Vec F n)) (S : List (Fin n))
    (hnd : S.Nodup) (hs : SpansOn us S) : S.length≤us.length := by
  classical
  induction len : us.length using Nat.strongRecOn generalizing us S with
  | ind m ih =>
    cases us with
    | nil =>
      cases S with
      | nil => exact Nat.zero_le _
      | cons h S =>
        obtain ⟨a,ha⟩ := hs h (by simp)
        have he := ha h (by simp)
        simp only [combine,axis,ite_true] at he
        exact False.elim (Field.zero_ne_one he)
    | cons u us =>
      simp only [List.length_cons] at len
      have hsmall : us.length<m := by omega
      by_cases hzero : ∀ c∈S, u c=0
      · have hspan : SpansOn us S := by
          intro h hh
          obtain ⟨a,ha⟩ := hs h hh
          refine ⟨fun i => a (i+1),?_⟩
          intro c hc
          have he := ha c hc
          change a 0*u c + combine us (fun i => a (i+1)) c = axis h c at he
          rw [hzero c hc] at he
          grind
        have hb := ih us.length hsmall us S hnd hspan rfl
        omega
      · have hhit : ∃ p∈S, u p≠0 := by
          apply Classical.byContradiction
          intro hn
          apply hzero
          intro c hc
          apply Classical.byContradiction
          intro hh
          exact hn ⟨c,hc,hh⟩
        obtain ⟨p,hp,hval⟩ := hhit
        let S' := S.erase p
        have hnd' : S'.Nodup := hnd.erase p
        have hspan' : SpansOn (us.map (eliminate u p)) S' := by
          intro h hh
          have hhS : h∈S := List.mem_of_mem_erase hh
          have hne : h≠p := by
            intro he
            subst h
            exact hnd.not_mem_erase hh
          obtain ⟨a,ha⟩ := hs h hhS
          refine ⟨fun i => a (i+1),?_⟩
          intro c hc
          have he := ha p hp
          rw [axis,ite_eq_right (Ne.symm hne)] at he
          rw [eliminate_head u p c us a hval he]
          exact ha c (List.mem_of_mem_erase hc)
        have hb := ih (us.map (eliminate u p)).length (by simpa using hsmall) (us.map (eliminate u p)) S' hnd' hspan' rfl
        have hlen : S'.length=S.length-1 := List.length_erase_of_mem hp
        have hpos : 0<S.length := by cases S <;> simp at hp ⊢
        simp only [List.length_map] at hb
        omega

/-- Indicator bits and finite sums for incidence double counting.
The count is actual list-filter length, not an assumed total. -/
def bit (b : Bool) : Nat := if b then 1 else 0

def nsum {I : Type} (xs : List I) (f : I → Nat) : Nat :=
  (xs.map f).sum

theorem nsum_add {I : Type} (xs : List I) (f g : I → Nat) :
    nsum xs (fun i => f i+g i)=nsum xs f+nsum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x+g x+nsum xs (fun i => f i+g i) = (f x+nsum xs f)+(g x+nsum xs g)
    rw [ih]
    omega

theorem nsum_mono {I : Type} (xs : List I) (f g : I → Nat)
    (h : ∀ i∈xs, f i≤g i) : nsum xs f≤nsum xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    change f x+nsum xs f≤g x+nsum xs g
    exact Nat.add_le_add (h x (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem nsum_const {I : Type} (xs : List I) (a : Nat) :
    nsum xs (fun _ => a)=xs.length*a := by
  induction xs with
  | nil => simp [nsum]
  | cons x xs ih =>
    change a+nsum xs (fun _ => a) = (xs.length+1)*a
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem nsum_filter_count {I : Type} (xs : List I) (p : I → Bool) :
    nsum xs (fun i => bit (p i))=(xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change bit (p x)+nsum xs (fun i => bit (p i))=((x::xs).filter p).length
    rw [ih]
    cases h : p x <;> simp [bit,h,Nat.add_comm]

theorem nsum_swap {I J : Type} (xs : List I) (ys : List J) (f : I → J → Nat) :
    nsum xs (fun i => nsum ys (f i)) = nsum ys (fun j => nsum xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0=nsum ys (fun _ => 0)
    rw [nsum_const,Nat.mul_zero]
  | cons x xs ih =>
    change nsum ys (f x)+nsum xs (fun i => nsum ys (f i)) =
      nsum ys (fun j => f x j+nsum xs (fun i => f i j))
    rw [nsum_add,ih]

abbrev slotRows (S : Fin k → Fin m → Vec F n) (i : Fin k) : List (Vec F n) :=
  (List.finRange m).map (S i)

def slotHitList {k n : Nat} (hit : Fin k → Fin n → Bool) (i : Fin k) : List (Fin n) :=
  (List.finRange n).filter (hit i)

def labelHitList {k n : Nat} (hit : Fin k → Fin n → Bool) (h : Fin n) : List (Fin k) :=
  (List.finRange k).filter (fun i => hit i h)

theorem slot_capacity {k m n : Nat} (S : Fin k → Fin m → Vec F n)
    (hit : Fin k → Fin n → Bool)
    (expansion : ∀ i h, hit i h=true →
      ∃ coeff : Nat → F, ∀ c, combine (slotRows S i) coeff c=axis h c)
    (i : Fin k) : (slotHitList hit i).length≤m := by
  have hnd : (slotHitList hit i).Nodup :=
    (List.nodup_finRange n).filter _
  have hspan : SpansOn (slotRows S i) (slotHitList hit i) := by
    intro h hh
    obtain ⟨a,ha⟩ := expansion i h (List.mem_filter.mp hh).2
    exact ⟨a,fun c _ => ha c⟩
  have he := spansOn_length (slotRows S i) (slotHitList hit i) hnd hspan
  simpa [slotRows] using he

/-- The exact total-incidence argument for arbitrary fields and sizes. -/
theorem scalar_count {k m n : Nat} (a : Nat) (S : Fin k → Fin m → Vec F n)
    (hit : Fin k → Fin n → Bool)
    (expansion : ∀ i h, hit i h=true →
      ∃ coeff : Nat → F, ∀ c, combine (slotRows S i) coeff c=axis h c)
    (labelBudget : ∀ h, a≤(labelHitList hit h).length) :
    n*a≤k*m := by
  have hlow : n*a ≤ nsum (List.finRange n) (fun h => nsum (List.finRange k) (fun i => bit (hit i h))) := by
    have h := nsum_mono (List.finRange n) (fun _ => a)
      (fun h => nsum (List.finRange k) (fun i => bit (hit i h))) (by
        intro h _
        rw [nsum_filter_count]
        exact labelBudget h)
    simpa [nsum_const] using h
  have hhigh : nsum (List.finRange k) (fun i => nsum (List.finRange n) (fun h => bit (hit i h))) ≤ k*m := by
    have h := nsum_mono (List.finRange k) (fun i => nsum (List.finRange n) (fun h => bit (hit i h)))
      (fun _ => m) (by
        intro i _
        rw [nsum_filter_count]
        exact slot_capacity S hit expansion i)
    simpa [nsum_const] using h
  rw [nsum_swap] at hlow
  exact Nat.le_trans hlow hhigh

theorem width_bound {k m n b a : Nat} (ha : 0<a) (hk : k=(b+1)*a)
    (S : Fin k → Fin m → Vec F n) (hit : Fin k → Fin n → Bool)
    (expansion : ∀ i h, hit i h=true →
      ∃ coeff : Nat → F, ∀ c, combine (slotRows S i) coeff c=axis h c)
    (labelBudget : ∀ h, a≤(labelHitList hit h).length) :
    n≤m*(b+1) := by
  have h := scalar_count a S hit expansion labelBudget
  rw [hk,Nat.mul_comm ((b+1)*a) m,← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h ha

/-- Use the actual expansion predicate, rather than a manually supplied
incidence table. Finite coefficients are extended by zero outside Fin m. -/
def extendCoeff {m : Nat} (coeff : Fin m → F) (j : Nat) : F :=
  if hj : j<m then coeff ⟨j,hj⟩ else 0

def axisInSpan {k m n : Nat} (S : Fin k → Fin m → Vec F n)
    (i : Fin k) (h : Fin n) : Prop :=
  ∃ coeff : Fin m → F, ∀ c,
    combine (slotRows S i) (extendCoeff coeff) c=axis h c

noncomputable def spanHit {k m n : Nat} (S : Fin k → Fin m → Vec F n)
    (i : Fin k) (h : Fin n) : Bool := by
  classical
  exact decide (axisInSpan S i h)

theorem spanHit_spec {k m n : Nat} (S : Fin k → Fin m → Vec F n)
    (i : Fin k) (h : Fin n) : spanHit S i h=true ↔ axisInSpan S i h := by
  classical
  simp [spanHit]

theorem actual_scalar_count {k m n : Nat} (a : Nat) (S : Fin k → Fin m → Vec F n)
    (labelBudget : ∀ h, a≤(labelHitList (spanHit S) h).length) :
    n*a≤k*m := by
  apply scalar_count a S (spanHit S) _ labelBudget
  intro i h hh
  obtain ⟨coeff,hc⟩ := (spanHit_spec S i h).mp hh
  exact ⟨extendCoeff coeff,hc⟩

theorem actual_width_bound {k m n b a : Nat} (ha : 0<a) (hk : k=(b+1)*a)
    (S : Fin k → Fin m → Vec F n)
    (labelBudget : ∀ h, a≤(labelHitList (spanHit S) h).length) :
    n≤m*(b+1) := by
  have h := actual_scalar_count a S labelBudget
  rw [hk,Nat.mul_comm ((b+1)*a) m,← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h ha

theorem nsum_saturates_ge {I : Type} (xs : List I) (f : I → Nat) (a : Nat)
    (h : ∀ i∈xs, a≤f i) (he : nsum xs f=xs.length*a) :
    ∀ i∈xs, f i=a := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    have htail : ∀ i∈xs, a≤f i := fun i hi => h i (by simp [hi])
    have hlow := nsum_mono xs (fun _ => a) f htail
    rw [nsum_const] at hlow
    have hx := h x (by simp)
    change f x+nsum xs f=(xs.length+1)*a at he
    rw [Nat.add_mul,Nat.one_mul] at he
    have hxe : f x=a := by omega
    have hte : nsum xs f=xs.length*a := by omega
    intro i hi
    rcases List.mem_cons.mp hi with hh|hh
    · subst i; exact hxe
    · exact ih htail hte i hh

theorem nsum_saturates_le {I : Type} (xs : List I) (f : I → Nat) (a : Nat)
    (h : ∀ i∈xs, f i≤a) (he : nsum xs f=xs.length*a) :
    ∀ i∈xs, f i=a := by
  induction xs with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    have htail : ∀ i∈xs, f i≤a := fun i hi => h i (by simp [hi])
    have hhigh := nsum_mono xs f (fun _ => a) htail
    rw [nsum_const] at hhigh
    have hx := h x (by simp)
    change f x+nsum xs f=(xs.length+1)*a at he
    rw [Nat.add_mul,Nat.one_mul] at he
    have hxe : f x=a := by omega
    have hte : nsum xs f=xs.length*a := by omega
    intro i hi
    rcases List.mem_cons.mp hi with hh|hh
    · subst i; exact hxe
    · exact ih htail hte i hh

/-- At equality in the scalar count, each slot contains exactly m
selected axes and every label is selected in exactly a slots. -/
theorem scalar_saturation {k m n : Nat} (a : Nat) (S : Fin k → Fin m → Vec F n)
    (hit : Fin k → Fin n → Bool)
    (expansion : ∀ i h, hit i h=true →
      ∃ coeff : Nat → F, ∀ c, combine (slotRows S i) coeff c=axis h c)
    (labelBudget : ∀ h, a≤(labelHitList hit h).length)
    (saturated : n*a=k*m) :
    (∀ i, (slotHitList hit i).length=m) ∧
      (∀ h, (labelHitList hit h).length=a) := by
  let rs := List.finRange k
  let cs := List.finRange n
  let rowSum := nsum rs (fun i => (slotHitList hit i).length)
  let colSum := nsum cs (fun h => (labelHitList hit h).length)
  have hr : rowSum = nsum rs (fun i => nsum cs (fun h => bit (hit i h))) := by
    unfold rowSum
    have he : (fun i => (slotHitList hit i).length) =
        (fun i => nsum cs (fun h => bit (hit i h))) := by
      funext i
      rw [nsum_filter_count]
      rfl
    rw [he]
  have hc : colSum = nsum cs (fun h => nsum rs (fun i => bit (hit i h))) := by
    unfold colSum
    have he : (fun h => (labelHitList hit h).length) =
        (fun h => nsum rs (fun i => bit (hit i h))) := by
      funext h
      rw [nsum_filter_count]
      rfl
    rw [he]
  have hsum : rowSum=colSum := by rw [hr,hc,nsum_swap]
  have hlow : n*a≤colSum := by
    have h := nsum_mono cs (fun _ => a) (fun h => (labelHitList hit h).length)
      (fun h _ => labelBudget h)
    rw [nsum_const] at h
    simpa [cs,colSum] using h
  have hhigh : rowSum≤k*m := by
    have h := nsum_mono rs (fun i => (slotHitList hit i).length) (fun _ => m)
      (fun i _ => slot_capacity S hit expansion i)
    rw [nsum_const] at h
    simpa [rs,rowSum] using h
  have hre : rowSum=k*m := by omega
  have hce : colSum=n*a := by omega
  constructor
  · intro i
    exact nsum_saturates_le rs _ m (fun i _ => slot_capacity S hit expansion i)
      (by simpa [rs,rowSum] using hre) i (List.mem_finRange i)
  · intro h
    exact nsum_saturates_ge cs _ a (fun h _ => labelBudget h)
      (by simpa [cs,colSum] using hce) h (List.mem_finRange h)

#print axioms SlotCount.combine_eliminate
#print axioms SlotCount.eliminate_head
#print axioms SlotCount.spansOn_length
#print axioms SlotCount.nsum_filter_count
#print axioms SlotCount.nsum_swap
#print axioms SlotCount.slot_capacity
#print axioms SlotCount.scalar_count
#print axioms SlotCount.width_bound
#print axioms SlotCount.spanHit_spec
#print axioms SlotCount.actual_scalar_count
#print axioms SlotCount.actual_width_bound
#print axioms SlotCount.scalar_saturation
end SlotCount
