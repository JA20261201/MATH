import Std

/-!
Minimal-positive-support kernel argument. Over an ordered field, let K
be a linear subspace of finite coordinate vectors. If every nonzero
nonnegative vector in K has every coordinate strictly positive and K
has a positive vector b, then K is exactly the line through b.

Finite selection of a maximal ratio is proved, not assumed. The proof
works for the restriction of a Gram kernel to a minimal support. Gram
symmetry and the theorem providing a nonnegative kernel vector (Gordan
or another alternative) are not needed in this algebraic step.
-/
namespace PositiveKernel
open Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [Std.IsLinearOrder F]
    [Std.LawfulOrderLT F] [OrderedRing F]

omit [Field F] [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem finite_maximum (n : Nat) (f : Fin (n+1) → F) :
    ∃ j : Fin (n+1), ∀ i, f i ≤ f j := by
  induction n with
  | zero =>
    refine ⟨0,?_⟩
    intro i
    have he : i=0 := by apply Fin.ext; omega
    rw [he]
    exact Std.le_refl _
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih (fun i => f i.succ)
    rcases (Std.le_total : f 0 ≤ f j.succ ∨ f j.succ ≤ f 0) with h | h
    · refine ⟨j.succ,?_⟩
      intro i
      exact Fin.cases h (fun l => hj l) i
    · refine ⟨0,?_⟩
      intro i
      exact Fin.cases (Std.le_refl _) (fun l => Std.le_trans (hj l) h) i

/-- A minimum-support restriction of a linear kernel is modeled by these
laws. Only closure under scalar multiplication and subtraction is used. -/
structure Kernel (F : Type) [Field F] (n : Nat) where
  mem : (Fin n → F) → Prop
  zero_mem : mem (fun _ => 0)
  smul_mem : ∀ a v, mem v → mem (fun i => a*v i)
  sub_mem : ∀ v w, mem v → mem w → mem (fun i => v i-w i)

def Nonnegative {n : Nat} (v : Fin n → F) : Prop := ∀ i, 0≤v i

def Positive {n : Nat} (v : Fin n → F) : Prop := ∀ i, 0<v i

/-- Comparison of ratios with positive denominators; the proof multiplies
by a nonnegative denominator and uses the actual field cancellation. -/
theorem ratio_sub_nonnegative {b z c : F} (hb : 0<b) (h : z/b≤c) :
    0≤c*b-z := by
  have hb0 : b≠0 := by grind
  have hnon : 0≤b := by grind
  have hmul := OrderedRing.mul_le_mul_of_nonneg_right h hnon
  rw [Field.div_mul_cancel hb0] at hmul
  grind

theorem ratio_sub_zero {b z c : F} (hb : 0<b) (h : z/b=c) :
    c*b-z=0 := by
  have he := Field.div_mul_cancel (x:=z) (y:=b) (by grind : b≠0)
  rw [h] at he
  grind

/-- Construct the candidate nonnegative kernel vector by subtracting
z from a maximal ratio multiple of b. One coordinate is zero. -/
theorem ratio_candidate {n : Nat} (K : Kernel F (n+1))
    (b z : Fin (n+1) → F) (hb : Positive b) (hbK : K.mem b) (hzK : K.mem z) :
    ∃ c : F, ∃ j : Fin (n+1),
      K.mem (fun i => c*b i-z i) ∧
      Nonnegative (fun i => c*b i-z i) ∧ c*b j-z j=0 := by
  obtain ⟨j,hj⟩ := finite_maximum n (fun i => z i / b i)
  let c := z j / b j
  refine ⟨c,j,K.sub_mem _ _ (K.smul_mem c b hbK) hzK,?_,?_⟩
  · intro i
    exact ratio_sub_nonnegative (hb i) (hj i)
  · exact ratio_sub_zero (hb j) rfl

/-- If the nonnegative nonzero kernel has no vector missing a coordinate,
every kernel vector is a scalar multiple of any positive kernel vector.
No extremal ratio is taken as an assumption. -/
theorem positive_kernel_line {n : Nat} (K : Kernel F n)
    (b : Fin n → F) (hb : Positive b) (hbK : K.mem b)
    (minimal : ∀ v, K.mem v → Nonnegative v →
      (∃ i, v i≠0) → Positive v) :
    ∀ z, K.mem z → ∃ c : F, ∀ i, z i=c*b i := by
  intro z hzK
  cases n with
  | zero =>
    exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n =>
    obtain ⟨c,j,hK,hpos,hzero⟩ := ratio_candidate K b z hb hbK hzK
    have hall : ∀ i, c*b i-z i=0 := by
      intro i
      by_cases he : c*b i-z i=0
      · exact he
      · have hh := minimal _ hK hpos ⟨i,he⟩ j
        change 0<c*b j-z j at hh
        rw [hzero] at hh
        grind
    refine ⟨c,?_⟩
    intro i
    have hh := hall i
    grind

/-- In the original unreduced coordinate space, the affine choice
statement can be applied after restricting to the nonempty minimal
support and identifying its coordinates with Fin n. -/
theorem kernel_exact_line {n : Nat} (K : Kernel F n)
    (b : Fin n → F) (hb : Positive b) (hbK : K.mem b)
    (minimal : ∀ v, K.mem v → Nonnegative v →
      (∃ i, v i≠0) → Positive v)
    (z : Fin n → F) :
    K.mem z ↔ ∃ c : F, z=(fun i => c*b i) := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := positive_kernel_line K b hb hbK minimal z h
    exact ⟨c,funext hc⟩
  · rintro ⟨c,rfl⟩
    exact K.smul_mem c b hbK

-- Full minimal-support version, without reindexing the support.
def Admissible {n : Nat} (K : Kernel F n) (v : Fin n → F) : Prop :=
  K.mem v ∧ Nonnegative v ∧ ∃ i, v i≠0

noncomputable def support {n : Nat} (v : Fin n → F) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun i => decide (v i≠0))

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem mem_support {n : Nat} (v : Fin n → F) (i : Fin n) :
    i∈support v ↔ v i≠0 := by
  classical
  simp [support,List.mem_finRange]

omit [LE F] [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem support_sublist {n : Nat} (v w : Fin n → F)
    (h : ∀ i, v i≠0 → w i≠0) : (support v).Sublist (support w) := by
  classical
  have hf : (support w).filter (fun i => decide (v i≠0)) = support v := by
    unfold support
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    by_cases hv : v i=0
    · simp [hv]
    · have hw := h i hv
      simp [hv,hw]
  rw [← hf]
  exact List.filter_sublist

omit [LT F] [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem minimum_support_exists {n : Nat} (K : Kernel F n)
    (hex : ∃ v, Admissible K v) :
    ∃ b, Admissible K b ∧ ∀ w, Admissible K w → (support b).length≤(support w).length := by
  classical
  obtain ⟨v,hv⟩ := hex
  induction hlen : (support v).length using Nat.strongRecOn generalizing v with
  | ind m ih =>
    by_cases h : ∃ w, Admissible K w ∧ (support w).length<m
    · obtain ⟨w,hw,hs⟩ := h
      exact ih _ hs w hw rfl
    · refine ⟨v,hv,?_⟩
      intro w hw
      by_cases hh : (support v).length≤(support w).length
      · exact hh
      · exact False.elim (h ⟨w,hw,by omega⟩)

omit [Field F] [LT F] [Std.LawfulOrderLT F] [OrderedRing F] in
theorem list_maximum {I : Type} (f : I → F) (xs : List I) (h : xs≠[]) :
    ∃ j∈xs, ∀ i∈xs, f i≤f j := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases he : xs=[]
    · subst xs
      refine ⟨x,by simp,?_⟩
      intro i hi
      have hi' : i=x := by simpa using hi
      rw [hi']
      exact Std.le_refl _
    · obtain ⟨j,hj,hmax⟩ := ih he
      rcases (Std.le_total : f x ≤ f j ∨ f j ≤ f x) with hc|hc
      · refine ⟨j,by simp [hj],?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with hi|hi
        · subst i; exact hc
        · exact hmax i hi
      · refine ⟨x,by simp,?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with hi|hi
        · subst i; exact Std.le_refl _
        · exact Std.le_trans (hmax i hi) hc

theorem minimum_support_line {n : Nat} (K : Kernel F n) (b : Fin n → F)
    (hb : Admissible K b)
    (hmin : ∀ w, Admissible K w → (support b).length≤(support w).length)
    (z : Fin n → F) (hzK : K.mem z)
    (hz : ∀ i, z i≠0 → b i≠0) : ∃ c : F, ∀ i, z i=c*b i := by
  classical
  obtain ⟨hbK,hbnon,i,hi⟩ := hb
  have hnonempty : support b≠[] := List.ne_nil_of_mem ((mem_support b i).mpr hi)
  obtain ⟨j,hj,hmax⟩ := list_maximum (fun l => z l/b l) (support b) hnonempty
  let c := z j/b j
  let w : Fin n → F := fun l => c*b l-z l
  have hwK : K.mem w := K.sub_mem _ _ (K.smul_mem c b hbK) hzK
  have hw_out (l : Fin n) (h : b l=0) : w l=0 := by
    have hh : z l=0 := by
      by_cases he : z l=0
      · exact he
      · exact False.elim (hz l he h)
    dsimp [w]
    rw [h,hh]
    grind
  have hnon : Nonnegative w := by
    intro l
    by_cases he : b l=0
    · rw [hw_out l he]
      exact Std.le_refl _
    · have hp : 0<b l := by have hn := hbnon l; grind
      exact ratio_sub_nonnegative hp (hmax l ((mem_support b l).mpr he))
  have hsub : ∀ l, w l≠0 → b l≠0 :=
    fun l hw he => hw (hw_out l he)
  have hwj : w j=0 := by
    have hne := (mem_support b j).mp hj
    have hpos : 0<b j := by have hn := hbnon j; grind
    exact ratio_sub_zero hpos rfl
  have hall : ∀ l, w l=0 := by
    intro l
    by_cases he : w l=0
    · exact he
    · have hAdm : Admissible K w := ⟨hwK,hnon,⟨l,he⟩⟩
      have hs : (support w).Sublist (support b) := support_sublist w b hsub
      have heq : (support w).length=(support b).length :=
        Nat.le_antisymm hs.length_le (hmin w hAdm)
      have hEq := hs.eq_of_length heq
      have hmem : j∈support w := by rw [hEq]; exact hj
      exact False.elim ((mem_support w j).mp hmem hwj)
  refine ⟨c,?_⟩
  intro l
  have hh := hall l
  dsimp [w] at hh
  grind

/-- Gordan or any external alternative provides a nonnegative nonzero
kernel vector. The smallest support is selected internally. The kernel
restricted to that support, even without choosing coordinate names, is
exactly the scalar line through the selected vector. -/
theorem minimal_kernel_support_exact_line {n : Nat} (K : Kernel F n)
    (hex : ∃ v, Admissible K v) :
    ∃ b, Admissible K b ∧
      (∀ w, Admissible K w → (support b).length≤(support w).length) ∧
      ∀ z, (K.mem z ∧ (∀ i, z i≠0 → b i≠0)) ↔
        ∃ c : F, z=(fun i => c*b i) := by
  obtain ⟨b,hb,hmin⟩ := minimum_support_exists K hex
  refine ⟨b,hb,hmin,?_⟩
  intro z
  constructor
  · rintro ⟨hzK,hz⟩
    obtain ⟨c,hc⟩ := minimum_support_line K b hb hmin z hzK hz
    exact ⟨c,funext hc⟩
  · rintro ⟨c,rfl⟩
    refine ⟨K.smul_mem c b hb.1,?_⟩
    intro i h he
    apply h
    change c*b i=0
    rw [he]
    grind

#print axioms PositiveKernel.finite_maximum
#print axioms PositiveKernel.ratio_sub_nonnegative
#print axioms PositiveKernel.ratio_sub_zero
#print axioms PositiveKernel.ratio_candidate
#print axioms PositiveKernel.positive_kernel_line
#print axioms PositiveKernel.kernel_exact_line
#print axioms PositiveKernel.minimum_support_exists
#print axioms PositiveKernel.list_maximum
#print axioms PositiveKernel.minimum_support_line
#print axioms PositiveKernel.minimal_kernel_support_exact_line

end PositiveKernel
