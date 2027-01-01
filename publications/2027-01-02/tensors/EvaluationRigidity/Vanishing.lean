import Std

namespace Vanishing
open Lean.Grind

variable {F : Type} [Field F]

/-- Allocate nodes into exactly a successive chunks of capacity d.
Empty chunks are kept, including all remaining chunks after exhaustion. -/
def chunks {T : Type} (d : Nat) : Nat → List T → List (List T)
  | 0, _ => []
  | a+1, xs => xs.take d :: chunks d a (xs.drop d)

theorem chunks_length {T : Type} (a d : Nat) (xs : List T) :
    (chunks d a xs).length = a := by
  induction a generalizing xs with
  | zero => rfl
  | succ a ih => simp [chunks,ih]

theorem chunks_size {T : Type} (a d : Nat) (xs : List T) :
    ∀ s ∈ chunks d a xs, s.length ≤ d := by
  induction a generalizing xs with
  | zero => simp [chunks]
  | succ a ih =>
    intro s hs
    rw [chunks,List.mem_cons] at hs
    rcases hs with h | h
    · subst s
      rw [List.length_take]
      exact Nat.min_le_left _ _
    · exact ih _ s h

/-- The allocated chunks really partition the given node list, preserving
order and multiplicity, if it fits the aggregate capacity. -/
theorem chunks_flatten {T : Type} (a d : Nat) (xs : List T)
    (h : xs.length ≤ a*d) : (chunks d a xs).flatten = xs := by
  induction a generalizing xs with
  | zero =>
    have he : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simp [chunks,he]
  | succ a ih =>
    rw [chunks,List.flatten_cons]
    have hdrop : (xs.drop d).length ≤ a*d := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at h
      omega
    rw [ih _ hdrop]
    exact List.take_append_drop d xs

/-- A chunk polynomial represented by its actual linear factors. -/
def chunkValue (s : List F) (y : F) : F :=
  (s.map (fun t => y-t)).prod

/-- A product of chunk polynomials, with no bound on coefficient values. -/
def productValue (ss : List (List F)) (y : F) : F :=
  (ss.map (fun s => chunkValue s y)).prod

theorem chunk_zero (s : List F) (y : F) (h : y ∈ s) : chunkValue s y=0 := by
  induction s with
  | nil => simp at h
  | cons t ts ih =>
    change (y-t)*chunkValue ts y=0
    rcases List.mem_cons.mp h with he | hm
    · subst t
      grind
    · rw [ih hm,Semiring.mul_zero]

theorem chunk_nonzero (s : List F) (y : F) (h : ∀ t ∈ s, t ≠ y) :
    chunkValue s y ≠ 0 := by
  induction s with
  | nil =>
    change (1:F) ≠ 0
    exact Ne.symm Field.zero_ne_one
  | cons t ts ih =>
    have ht : y-t ≠ 0 := by
      have hn := h t (by simp)
      grind
    have hr := ih (fun z hz => h z (by simp [hz]))
    change (y-t)*chunkValue ts y ≠ 0
    grind

theorem product_zero (ss : List (List F)) (y : F) (h : y ∈ ss.flatten) :
    productValue ss y=0 := by
  obtain ⟨s,hs,hy⟩ := List.mem_flatten.mp h
  induction ss with
  | nil => simp at hs
  | cons t ts ih =>
    change chunkValue t y*productValue ts y=0
    rcases List.mem_cons.mp hs with he | hm
    · subst t
      rw [chunk_zero s y hy,Semiring.zero_mul]
    · rw [ih (List.mem_flatten.mpr ⟨s,hm,hy⟩) hm,Semiring.mul_zero]

theorem product_nonzero (ss : List (List F)) (y : F)
    (h : ∀ t ∈ ss.flatten, t ≠ y) : productValue ss y ≠ 0 := by
  induction ss with
  | nil =>
    change (1:F) ≠ 0
    exact Ne.symm Field.zero_ne_one
  | cons s ts ih =>
    have hs : chunkValue s y ≠ 0 := chunk_nonzero s y
      (fun t ht => h t (List.mem_flatten.mpr ⟨s,by simp,ht⟩))
    have hr : productValue ts y ≠ 0 := ih (fun t ht => by
      obtain ⟨z,hz,htz⟩ := List.mem_flatten.mp ht
      exact h t (List.mem_flatten.mpr ⟨z,by simp [hz],htz⟩))
    change chunkValue s y*productValue ts y ≠ 0
    grind

/-- Explicit product witness: a factors of at most d prescribed
linear roots each, vanishing on all nodes and nonzero at x. -/
theorem vanishing_witness (a d : Nat) (nodes : List F) (x : F)
    (hsize : nodes.length ≤ a*d) (hne : ∀ y ∈ nodes, y ≠ x) :
    ∃ ss : List (List F), ss.length=a ∧ (∀ s ∈ ss, s.length ≤ d) ∧
      ss.flatten=nodes ∧ (∀ y ∈ nodes, productValue ss y=0) ∧
      productValue ss x ≠ 0 := by
  let ss := chunks d a nodes
  have he : ss.flatten=nodes := chunks_flatten a d nodes hsize
  refine ⟨ss,chunks_length a d nodes,chunks_size a d nodes,he,?_,?_⟩
  · intro y hy
    apply product_zero
    rw [he]
    exact hy
  · apply product_nonzero
    rw [he]
    exact hne

theorem sum_zero_on {T : Type} (xs : List T) (f : T → F)
    (hz : ∀ t ∈ xs, f t=0) : (xs.map f).sum=0 := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    change f t+(ts.map f).sum=0
    rw [hz t (by simp),ih (fun z hz' => hz z (by simp [hz']))]
    grind

/-- Even with arbitrary coefficients on the nodes, the evaluation at x
cannot be represented on every such product. The witness gives a
literal finite zero sum on one side and a nonzero value on the other. -/
theorem no_evaluation_representation (a d : Nat) (nodes : List F) (x : F)
    (weight : F → F)
    (hsize : nodes.length ≤ a*d) (hne : ∀ y ∈ nodes, y ≠ x)
    (hrep : ∀ ss : List (List F), ss.length=a → (∀ s ∈ ss, s.length ≤ d) →
      productValue ss x = (nodes.map (fun y => weight y*productValue ss y)).sum) :
    False := by
  obtain ⟨ss,hsl,hsc,_,hzero,hnz⟩ := vanishing_witness a d nodes x hsize hne
  have he := hrep ss hsl hsc
  have H : (nodes.map (fun y => weight y*productValue ss y)).sum = 0 := by
    apply sum_zero_on
    intro y hy
    rw [hzero y hy,Semiring.mul_zero]
  exact hnz (he.trans H)

#print axioms Vanishing.chunks_length
#print axioms Vanishing.chunks_size
#print axioms Vanishing.chunks_flatten
#print axioms Vanishing.chunk_zero
#print axioms Vanishing.chunk_nonzero
#print axioms Vanishing.product_zero
#print axioms Vanishing.product_nonzero
#print axioms Vanishing.vanishing_witness
#print axioms Vanishing.sum_zero_on
#print axioms Vanishing.no_evaluation_representation

end Vanishing
