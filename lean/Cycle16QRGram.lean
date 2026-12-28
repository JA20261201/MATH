import Cycle15QRFrame

/- The terminal QR factor has B=[0;UᵀU+XᵀX]. Construct B entrywise from
   the *actual rows* of U and X; the orthonormal frame assumption is only
   about the QR test, never about B or an assumed bound on its operator norm. -/
open Lean.Grind Std
open Cycle15.QRFrame
namespace Cycle16.QRGram
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]
open OrderedRing
variable {I J : Type}

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem total_append {D : Type} (xs ys : List D) (v : D → K) :
    total (xs ++ ys) v = total xs v + total ys v := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [List.cons_append,total]; grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem total_zero {D : Type} (xs : List D) :
    total xs (fun _ => (0:K)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total]; grind

abbrev coords (xs : List I) (ys : List J) : List (Sum I J) :=
  xs.map Sum.inl ++ ys.map Sum.inr
def pad (x : J → K) : Sum I J → K := Sum.elim (fun _ => 0) x

theorem pad_dot (xs : List I) (ys : List J) (x y : J → K) :
    dot (coords xs ys) (pad x) (pad y) = dot ys x y := by
  unfold dot coords
  rw [total_append, total_map, total_map]
  simp only [pad, Sum.elim_inl, Sum.elim_inr]
  have h : total xs (fun _ => (0:K)*0) = 0 := by
    rw [total_congr xs (g:=fun _ => (0:K)) (by intros; grind),total_zero]
  grind

/-- A rectangular rank-r frame controls a single dyad without normalizing
either of its vectors. There are no divisions or square roots at zero. -/
theorem arbitrary_dyad_control (xs : List I) (ys : List J) (f : List (Dyad I J K))
    (u : I → K) (v : J → K) (hf : Good xs ys f) :
    2*frob xs ys (matOf f) (fun i j => u i*v j) ≤ dot xs u u + dot ys v v := by
  rw [frob_dyad]
  have hu := bessel xs (f.map Prod.fst) u hf.1
  have hv := bessel ys (f.map Prod.snd) v hf.2
  rw [total_map] at hu hv
  have hh := total_mono f (fun z => (2:K)*(dot xs z.1 u * dot ys z.2 v))
    (fun z => (dot xs z.1 u)^2 + (dot ys z.2 v)^2) (by
      intro z _
      have hp := sq_nonneg (a:=dot xs z.1 u-dot ys z.2 v)
      grind)
  rw [total_mul,total_add] at hh
  grind

/-- The first block of rows is literally zero; on the other block this is
the sum of the Gram dyads of the rows, not an abstract PSD hypothesis. -/
def paddedGram : List (J → K) → Sum I J → J → K
  | [],_,_ => 0
  | w::ws,i,j => pad w i * w j + paddedGram ws i j

theorem row_gram_control (xs : List I) (ys : List J) (rows : List (J → K))
    (f : List (Dyad (Sum I J) J K)) (hf : Good (coords xs ys) ys f) :
    frob (coords xs ys) ys (matOf f) (paddedGram rows) ≤
      total rows (fun w => dot ys w w) := by
  induction rows with
  | nil => change frob _ _ _ (fun _ _ => (0:K)) ≤ 0; rw [frob_zero_right]; grind
  | cons w ws ih =>
    have h := arbitrary_dyad_control (coords xs ys) ys f (pad w) w hf
    rw [pad_dot] at h
    change frob _ _ _ (fun i j => pad w i*w j + paddedGram ws i j) ≤
      dot ys w w + total ws (fun v => dot ys v v)
    rw [frob_add_right]
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem paddedGram_eq (rows : List (J → K)) (i : Sum I J) (j : J) :
    paddedGram rows i j =
      Sum.elim (fun _ => 0) (fun k => total rows (fun v => v k*v j)) i := by
  induction rows with
  | nil => cases i <;> rfl
  | cons w ws ih =>
    change pad w i*w j+paddedGram ws i j = _
    rw [ih]
    cases i <;> simp [pad,total] <;> grind

def blockGram (xs : List I) (ys : List J) (U : I → J → K) (X : J → J → K)
    (i : Sum I J) (j : J) : K := Sum.elim (fun _ => 0) (fun k =>
      total xs (fun a => U a k*U a j) + total ys (fun a => X a k*X a j)) i

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem blockGram_rows (xs : List I) (ys : List J) (U : I → J → K) (X : J → J → K) :
    blockGram xs ys U X = paddedGram (xs.map U ++ ys.map X) := by
  funext i j
  rw [paddedGram_eq]
  cases i <;> simp only [blockGram,Sum.elim_inl,Sum.elim_inr]
  rw [total_append,total_map,total_map]

/-- The exact terminal-factor estimate ⟨B,S⟩≤R for the matrices in the paper.
Rectangular, rank-zero and singular inputs are included. -/
theorem terminal_gram_bound (xs : List I) (ys : List J) (U : I → J → K)
    (X : J → J → K) (f : List (Dyad (Sum I J) J K)) (hf : Good (coords xs ys) ys f) :
    frob (coords xs ys) ys (blockGram xs ys U X) (matOf f) ≤
      frob xs ys U U + frob ys ys X X := by
  rw [frob_sym,blockGram_rows]
  have h := row_gram_control xs ys (xs.map U ++ ys.map X) f hf
  rw [total_append,total_map,total_map] at h
  exact h

#print axioms arbitrary_dyad_control
#print axioms row_gram_control
#print axioms blockGram_rows
#print axioms terminal_gram_bound
end Cycle16.QRGram

