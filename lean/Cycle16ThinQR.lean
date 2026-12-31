import Cycle15QRFrame

/- A coordinate thin-QR construction independent of any particular determinant.
Input columns are stored newest first; thus "preceding" columns are the tail.
Only scalar positive square-root existence is required of the ordered field.
The input independence predicate is the usual increasing-span characterization,
not a condition on precomputed QR diagonal values. -/
open Lean.Grind Std
open Cycle15.QRFrame
namespace Cycle16.ThinQR
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]
open OrderedRing

inductive Span (vs : List (I → K)) : (I → K) → Prop where
  | zero : Span vs (fun _ => 0)
  | gen {a} : a ∈ vs → Span vs a
  | add {a b} : Span vs a → Span vs b → Span vs (fun i => a i + b i)
  | scale (c : K) {a} : Span vs a → Span vs (fun i => c * a i)

def Independent : List (I → K) → Prop
  | [] => True
  | v::vs => ¬ Span vs v ∧ Independent vs

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem span_weaken {vs qs : List (I → K)} (h : ∀ v ∈ vs, Span qs v)
    {w : I → K} (hw : Span vs w) : Span qs w := by
  induction hw with
  | zero => exact .zero
  | gen hm => exact h _ hm
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | scale c _ ih => exact .scale c ih

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem span_cons {vs : List (I → K)} {a w : I → K} (h : Span vs w) :
    Span (a::vs) w := span_weaken (fun _ hm => .gen (by simp [hm])) h

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem span_sub {vs : List (I → K)} {u v : I → K} (hu : Span vs u) (hv : Span vs v) :
    Span vs (fun i => u i-v i) := by
  have h := Span.add hu (Span.scale (-1 : K) hv)
  have e : (fun i => u i + (-1:K)*v i) = (fun i => u i-v i) := by funext i; grind
  rw [e] at h
  exact h

def strip (xs : List I) (v : I → K) : List (I → K) → (I → K)
  | [] => v
  | q::qs => remove xs q (strip xs v qs)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem strip_span (xs : List I) (v : I → K) (qs : List (I → K)) :
    Span qs (fun i => v i-strip xs v qs i) := by
  induction qs with
  | nil =>
    have e : (fun i => v i - strip xs v [] i) = (fun _ => 0) := by funext i; simp [strip] <;> grind
    rw [e]; exact .zero
  | cons q qs ih =>
    have h := Span.add (span_cons (a:=q) ih)
      (Span.scale (dot xs q (strip xs v qs)) (Span.gen (List.mem_cons_self : q ∈ q::qs)))
    have e : (fun i => (v i-strip xs v qs i) + dot xs q (strip xs v qs)*q i) =
              (fun i => v i-strip xs v (q::qs) i) := by
      funext i
      change v i-strip xs v qs i + dot xs q (strip xs v qs)*q i =
        v i - (strip xs v qs i - dot xs q (strip xs v qs)*q i)
      grind
    rw [e] at h; exact h

theorem strip_perp (xs : List I) (v : I → K) (qs : List (I → K)) (hq : Frame xs qs) :
    ∀ w ∈ qs, dot xs w (strip xs v qs) = 0 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨hunit,horth,hframe⟩ := hq
    intro w hw; rcases List.mem_cons.mp hw with he|ht
    · subst w
      have h := dot_shift xs (dot xs q (strip xs v qs)) q q (strip xs v qs)
      change dot xs q (strip xs v (q::qs)) = _ at h
      grind
    · have h := dot_shift xs (dot xs q (strip xs v qs)) w q (strip xs v qs)
      change dot xs w (strip xs v (q::qs)) = _ at h
      have a := ih hframe w ht
      have b := horth w ht
      grind

theorem strip_contract (xs : List I) (v : I → K) (qs : List (I → K)) (hq : Frame xs qs) :
    dot xs (strip xs v qs) (strip xs v qs) ≤ dot xs v v := by
  induction qs with
  | nil => exact Std.le_refl _
  | cons q qs ih =>
    obtain ⟨hunit,_,hframe⟩ := hq
    have h := remove_norm xs q (strip xs v qs) hunit
    have hle := ih hframe
    have hp := sq_nonneg (a:=dot xs q (strip xs v qs))
    change dot xs (strip xs v (q::qs)) (strip xs v (q::qs)) + _ = _ at h
    grind

theorem dot_scale (xs : List I) (c : K) (a b : I → K) :
    dot xs a (fun i => c*b i) = c*dot xs a b := by
  unfold dot
  rw [← total_mul]
  apply total_congr; intro i _; grind

theorem dot_plus (xs : List I) (a b c : I → K) :
    dot xs a (fun i => b i+c i) = dot xs a b + dot xs a c := by
  unfold dot; rw [← total_add]
  apply total_congr; intro i _; grind

theorem perp_span (xs : List I) (q : I → K) {vs : List (I → K)}
    (h : ∀ w ∈ vs, dot xs q w = 0) {v : I → K} (hv : Span vs v) :
    dot xs q v = 0 := by
  induction hv with
  | zero =>
    have e : (fun _ : I => (0:K)) = (fun i => (0:K)*q i) := by funext i; grind
    rw [e,dot_scale]; grind
  | gen hm => exact h _ hm
  | add _ _ a b => rw [dot_plus, a, b]; grind
  | scale _ _ ih => rw [dot_scale,ih]; grind

theorem dot_zero_entry (xs : List I) (v : I → K) (h : dot xs v v = 0) :
    ∀ i ∈ xs, v i = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hp := dot_pos xs v
    have hq := sq_nonneg (a:=v x)
    change v x*v x+dot xs v v=0 at h
    have hx : v x = 0 := by grind
    have hr : dot xs v v = 0 := by grind
    intro i hi; rcases List.mem_cons.mp hi with he|ht
    · exact he ▸ hx
    · exact ih hr i ht

/-- In reverse column order: v=s*q+an earlier-frame combination, where
the diagonal s is its actual frame-coordinate and is controlled by the
original column norm. -/
inductive QR (xs : List I) : List (I → K) → List (I → K) → Prop where
  | nil : QR xs [] []
  | step {vs qs} (v q : I → K) (prev : QR xs vs qs)
      (pos : 0 < dot xs q v) (bound : (dot xs q v)^2 ≤ dot xs v v)
      (tri : Span qs (fun i => v i - dot xs q v*q i)) : QR xs (v::vs) (q::qs)

/-- Build the orthonormal frame, all positive triangular diagonals, and
all squared contraction inequalities. No QR witnesses are inputs. -/
theorem construct (xs : List I) (cover : ∀ i, i ∈ xs)
    (root : ∀ z : K, 0 < z → ∃ s, 0 < s ∧ s*s = z)
    (vs : List (I → K)) (ind : Independent vs) :
    ∃ qs, Frame xs qs ∧ QR xs vs qs ∧ ∀ q ∈ qs, Span vs q := by
  induction vs with
  | nil => exact ⟨[], trivial, .nil, by simp⟩
  | cons v vs ih =>
    obtain ⟨hnew,hold⟩ := ind
    obtain ⟨qs,hframe,hqr,hspan⟩ := ih hold
    let r := strip xs v qs
    let D := fun i => v i-r i
    have hd : Span qs D := strip_span xs v qs
    have hr0 := dot_pos xs r
    have hr : 0 < dot xs r r := by
      by_cases hn : 0 < dot xs r r
      · exact hn
      exfalso
      have hz : dot xs r r = 0 := by grind
      have re (i : I) : r i = 0 := dot_zero_entry xs r hz i (cover i)
      have ed : D = v := by funext i; dsimp [D]; rw [re]; grind
      have hbad := span_weaken hspan hd
      exact hnew (ed ▸ hbad)
    obtain ⟨s,hs,hsq⟩ := root _ hr
    have hne : s≠0 := by grind
    have hc := Field.mul_inv_cancel (a:=s) hne
    let q := fun i => s⁻¹*r i
    have hp (w) (hw : w ∈ qs) : dot xs w r = 0 := strip_perp xs v qs hframe w hw
    have hp' (w) (hw : w ∈ qs) : dot xs q w = 0 := by
      rw [dot_sym]; dsimp [q]; rw [dot_scale,hp w hw]; grind
    have hqunit : dot xs q q = 1 := by
      change dot xs q (fun i => s⁻¹*r i) = 1
      rw [dot_scale,dot_sym]; dsimp [q]; rw [dot_scale,← hsq]; grind
    have hqframe : Frame xs (q::qs) :=
      ⟨hqunit,fun w hw => (dot_sym xs w q).trans (hp' w hw),hframe⟩
    have hdiag : dot xs q v = s := by
      have zero := perp_span xs q hp' hd
      have step : v = (fun i => D i+r i) := by funext i; dsimp [D]; grind
      have hb : dot xs q r = s := by
        rw [dot_sym]; dsimp [q]; rw [dot_scale,← hsq]; grind
      calc dot xs q v = dot xs q (fun i => D i+r i) := congrArg _ step
           _ = s := by rw [dot_plus,zero,hb]; grind
    have le := strip_contract xs v qs hframe
    change dot xs r r ≤ dot xs v v at le
    have tri : (fun i => v i - dot xs q v*q i) = D := by
      funext i; rw [hdiag]; dsimp [q,D]; grind
    have qmade : Span (v::vs) q := by
      have hD := span_cons (a:=v) (span_weaken hspan hd)
      have vmem : Span (v::vs) v := .gen (by simp)
      have hR := span_sub vmem hD
      have e : (fun i => v i-D i) = r := by funext i; dsimp [D]; grind
      rw [e] at hR
      exact .scale _ hR
    refine ⟨q::qs,hqframe,.step v q hqr (by rw [hdiag]; exact hs)
      (by rw [hdiag]; grind) (by rw [tri]; exact hd),?_⟩
    intro w hw; rcases List.mem_cons.mp hw with he|ht
    · exact he ▸ qmade
    · exact span_cons (hspan _ ht)


/-- A contraction on each incoming unit column has no expanding QR diagonal.
This conclusion refers to the actual dot products obtained by construction. -/
theorem diagonals_contraction {xs : List I} {vs qs : List (I → K)}
    (h : QR xs vs qs) (contract : ∀ v ∈ vs, dot xs v v ≤ 1) :
    ∀ s ∈ List.zipWith (fun q v => dot xs q v) qs vs, 0 < s ∧ s ≤ 1 := by
  induction h with
  | nil => simp
  | @step vs qs v q prev pos bound tri ih =>
    intro s hs
    change s ∈ dot xs q v :: List.zipWith (fun a b => dot xs a b) qs vs at hs
    rcases List.mem_cons.mp hs with he|ht
    · subst s
      have hb := contract v (by simp)
      have hsq := sq_nonneg (a:=dot xs q v-1)
      have hs : dot xs q v ≤ 1 := by grind
      exact ⟨pos,hs⟩
    · exact ih (fun w hw => contract w (by simp [hw])) _ ht

omit [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- A QR output row indexed by its newest vector annihilates every earlier
original column.  Together with positive diagonal this is the actual
coordinate triangular condition rather than a hypothesized triangle. -/
theorem qr_span_reverse {xs : List I} {vs qs : List (I → K)} (h : QR xs vs qs) :
    ∀ v ∈ vs, Span qs v := by
  induction h with
  | nil => simp
  | @step vs qs v q prev pos bound tri ih =>
    intro w hw
    rcases List.mem_cons.mp hw with he|ht
    · subst w
      have t := Span.add (span_cons (a:=q) tri)
        (Span.scale (dot xs q v) (Span.gen (List.mem_cons_self : q ∈ q::qs)))
      have e : (fun i => (v i-dot xs q v*q i)+dot xs q v*q i) = v := by funext i; grind
      rw [e] at t; exact t
    · exact span_cons (ih _ ht)

theorem triangular_offdiag {xs : List I} {vs qs : List (I → K)} {q : I → K}
    (hframe : Frame xs (q::qs)) (h : QR xs vs qs) :
    ∀ v ∈ vs, dot xs q v = 0 := by
  obtain ⟨_,horth,_⟩ := hframe
  intro v hv
  apply perp_span xs q (fun w hw => (dot_sym xs q w).trans (horth w hw))
  exact qr_span_reverse h v hv

#print axioms diagonals_contraction
#print axioms triangular_offdiag

#print axioms strip_span
#print axioms strip_perp
#print axioms strip_contract
#print axioms construct
end Cycle16.ThinQR

