import Std

namespace BlockProjection
open Lean.Grind
variable {F I : Type} [Field F]

/-- Coordinate values of a finite linear combination. -/
def combine : List (I → F) → (Nat → F) → I → F
  | [],_,_ => 0
  | u::us,a,i => a 0 * u i + combine us (fun j => a (j+1)) i

def axis [DecidableEq I] (p : I) : I → F := fun i => if i=p then 1 else 0

def Fits (gs : List (I → F)) (xs : List I) (v : I → F) : Prop :=
  ∃ a : Nat → F, ∀ i ∈ xs, combine gs a i=v i

def FullOn (gs : List (I → F)) (xs : List I) : Prop :=
  ∀ v : I → F, Fits gs xs v

theorem combine_zero (gs : List (I → F)) (i : I) :
    combine gs (fun _ => 0) i=0 := by
  induction gs with
  | nil => rfl
  | cons u us ih =>
    change 0*u i+combine us (fun _=>0) i=0
    rw [ih]
    grind

theorem combine_add (gs : List (I → F)) (a b : Nat → F) (c : F) (i : I) :
    combine gs (fun j => a j+c*b j) i = combine gs a i+c*combine gs b i := by
  induction gs generalizing a b with
  | nil => simp only [combine]; grind
  | cons u us ih =>
    simp only [combine,ih]
    grind

theorem fits_add (gs : List (I → F)) (xs : List I) (v w : I → F) (c : F)
    (hv : Fits gs xs v) (hw : Fits gs xs w) :
    Fits gs xs (fun i => v i+c*w i) := by
  obtain ⟨a,ha⟩ := hv
  obtain ⟨b,hb⟩ := hw
  exact ⟨fun j => a j+c*b j,fun i hi => by rw [combine_add,ha i hi,hb i hi]⟩

/-- A finite list of coordinate axes suffices for arbitrary assignments. -/
theorem full_of_axes [DecidableEq I] (gs : List (I → F)) (xs : List I)
    (h : ∀ p ∈ xs, Fits gs xs (axis p)) : FullOn gs xs := by
  intro v
  have build : ∀ ys : List I, (∀ x ∈ ys,x ∈ xs) →
      ∃ w : I → F, Fits gs xs w ∧ ∀ x∈ys,w x=v x := by
    intro ys
    induction ys with
    | nil =>
      intro _
      exact ⟨fun _=>0,⟨fun _=>0,fun i _ => combine_zero gs i⟩,by simp⟩
    | cons p ys ih =>
      intro hsub
      obtain ⟨w,hw,hwy⟩ := ih (fun x hx => hsub x (by simp [hx]))
      have hp := h p (hsub p (by simp))
      refine ⟨fun i => w i+(v p-w p)*axis p i,fits_add gs xs w (axis p) _ hw hp,?_⟩
      intro i hi
      by_cases he : i=p
      · subst i
        simp only [axis,ite_true]
        grind
      · have hh : i∈ys := by simpa [he] using hi
        simp only [axis,he,ite_false,hwy i hh]
        grind
  obtain ⟨w,⟨a,ha⟩,hv⟩ := build xs (fun _ hx=>hx)
  exact ⟨a,fun i hi=>(ha i hi).trans (hv i hi)⟩

/-- Removing one extra generator loses at most one coordinate.
If the remaining generators fail to fill the projection, a missing
coordinate axis gives a nonzero pivot in the discarded generator. -/
theorem remove_one [DecidableEq I] (u : I → F) (gs : List (I → F))
    (xs : List I) (h : FullOn (u::gs) xs) :
    ∃ bad : List I, bad.length ≤ 1 ∧ FullOn gs (xs.filter (fun i => !bad.contains i)) := by
  classical
  by_cases hg : FullOn gs xs
  · refine ⟨[],by simp,?_⟩
    intro v
    obtain ⟨a,ha⟩ := hg v
    exact ⟨a,fun i hi => ha i (List.mem_filter.mp hi).1⟩
  · have hm : ∃ p∈xs, ¬ Fits gs xs (axis p) := by
      apply Classical.byContradiction
      intro hn
      apply hg
      apply full_of_axes
      intro p hp
      apply Classical.byContradiction
      intro hf
      exact hn ⟨p,hp,hf⟩
    obtain ⟨p,hp,hn⟩ := hm
    obtain ⟨a,ha⟩ := h (axis p)
    have ha0 : a 0 ≠ 0 := by
      intro hz
      apply hn
      refine ⟨fun j => a (j+1),?_⟩
      intro i hi
      have he := ha i hi
      change a 0*u i + combine gs (fun j => a (j+1)) i = axis p i at he
      rw [hz] at he
      grind
    refine ⟨[p],by simp,?_⟩
    intro v
    obtain ⟨b,hb⟩ := h v
    refine ⟨fun j => b (j+1)-(b 0/a 0)*a (j+1),?_⟩
    intro i hi
    have hh := List.mem_filter.mp hi
    have hi' : i∈xs := hh.1
    have hip : i≠p := by simpa using hh.2
    have he := ha i hi'
    change a 0*u i+combine gs (fun j=>a (j+1)) i=axis p i at he
    simp only [axis,hip,ite_false] at he
    have hv := hb i hi'
    change b 0*u i+combine gs (fun j=>b (j+1)) i=v i at hv
    have hdiv : (b 0/a 0)*a 0=b 0 := by
      rw [Field.div_eq_mul_inv]
      have hc := Field.mul_inv_cancel ha0
      grind
    have hcoeff : (fun j => b (j+1)-(b 0/a 0)*a (j+1)) =
        (fun j => b (j+1)+(-(b 0/a 0))*a (j+1)) := by
      funext j
      grind
    rw [hcoeff,combine_add]
    grind

/-- Discard any finite list of auxiliary generators. The number of lost
coordinates is bounded by the number of discarded vectors. -/
theorem remove_many [DecidableEq I] (extra gs : List (I → F)) (xs : List I)
    (h : FullOn (extra++gs) xs) :
    ∃ bad : List I, bad.length ≤ extra.length ∧
      FullOn gs (xs.filter (fun i => !bad.contains i)) := by
  induction extra generalizing xs with
  | nil =>
    refine ⟨[],by simp,?_⟩
    intro v
    obtain ⟨a,ha⟩ := h v
    exact ⟨a,fun i hi => ha i (List.mem_filter.mp hi).1⟩
  | cons u extra ih =>
    obtain ⟨bad₁,hlen₁,h₁⟩ := remove_one u (extra++gs) xs h
    obtain ⟨bad₂,hlen₂,h₂⟩ := ih _ h₁
    refine ⟨bad₁++bad₂,by simp; omega,?_⟩
    intro v
    obtain ⟨a,ha⟩ := h₂ v
    refine ⟨a,fun i hi => ha i (List.mem_filter.mpr ⟨?_,?_⟩)⟩
    · apply List.mem_filter.mpr
      have he := (List.mem_filter.mp hi)
      have hn : i ∉ bad₁ ∧ i ∉ bad₂ := by simpa using he.2
      exact ⟨he.1,by simpa using hn.1⟩
    · have he := (List.mem_filter.mp hi).2
      simp at he
      simpa using he.2

/-- Arbitrarily grouped coordinates: remove the labels of the lost
coordinates, not merely the individual missing coordinates. All values in
all retained blocks can be specified at once. -/
theorem block_projection {J : Type} [DecidableEq I] [DecidableEq J]
    (block : I → J) (extra gs : List (I → F)) (xs : List I)
    (d : Nat) (hd : extra.length ≤ d)
    (h : FullOn (extra++gs) xs) :
    ∃ bad : List J, bad.length ≤ d ∧
      ∀ v : I → F, ∃ a : Nat → F, ∀ i ∈ xs, block i ∉ bad → combine gs a i=v i := by
  obtain ⟨bad,hlen,hgood⟩ := remove_many extra gs xs h
  refine ⟨bad.map block,by simpa using Nat.le_trans hlen hd,?_⟩
  intro v
  obtain ⟨a,ha⟩ := hgood v
  refine ⟨a,fun i hi hb => ha i (List.mem_filter.mpr ⟨hi,?_⟩)⟩
  have hn : i ∉ bad := fun he => hb (List.mem_map.mpr ⟨i,he,rfl⟩)
  simpa using hn

/-- In particular for rectangular coordinates every retained full row
admits simultaneous arbitrary assignments. Coverage is supplied by xs;
no enumeration or equality of dimensions is assumed. -/
theorem rectangular_projection {m b : Nat}
    (extra gs : List (Fin m × Fin b → F)) (xs : List (Fin m × Fin b))
    (hcover : ∀ i, i ∈ xs) (d : Nat) (hd : extra.length≤d)
    (h : FullOn (extra++gs) xs) :
    ∃ bad : List (Fin m), bad.length≤d ∧
      ∀ v : Fin m × Fin b → F, ∃ a : Nat → F,
        ∀ j : Fin m, j∉bad → ∀ c : Fin b, combine gs a (j,c)=v (j,c) := by
  obtain ⟨bad,hb,hgood⟩ := block_projection Prod.fst extra gs xs d hd h
  refine ⟨bad,hb,?_⟩
  intro v
  obtain ⟨a,ha⟩ := hgood v
  exact ⟨a,fun j hj c => ha (j,c) (hcover _) hj⟩

/-- Axis-span input version of the block theorem. The hypotheses are
explicit finite linear expansions of the coordinate axes in the combined
generator list; no prior projection-surjectivity condition is used. -/
theorem block_projection_from_axes {J : Type} [DecidableEq I] [DecidableEq J]
    (block : I → J) (extra gs : List (I → F)) (xs : List I)
    (d : Nat) (hd : extra.length ≤ d)
    (h : ∀ p ∈ xs, Fits (extra++gs) xs (axis p)) :
    ∃ bad : List J, bad.length ≤ d ∧
      ∀ v : I → F, ∃ a : Nat → F, ∀ i ∈ xs, block i ∉ bad → combine gs a i=v i :=
  block_projection block extra gs xs d hd (full_of_axes _ _ h)

#print axioms BlockProjection.combine_zero
#print axioms BlockProjection.combine_add
#print axioms BlockProjection.full_of_axes
#print axioms BlockProjection.remove_one
#print axioms BlockProjection.remove_many
#print axioms BlockProjection.block_projection
#print axioms BlockProjection.rectangular_projection
#print axioms BlockProjection.block_projection_from_axes

end BlockProjection
