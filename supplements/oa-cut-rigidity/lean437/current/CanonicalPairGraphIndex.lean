import CanonicalCover
import TensorCleanGraph

noncomputable section
open OA9Third OAGeneralCuts OAGeneralRigidity
namespace OACanonicalPairGraphIndex
open OACanonicalCover
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def axisSet (D : Nat) : Finset (Fin 4) :=
  Finset.univ.filter (fun i => sel D i.val = true)
abbrev PairMask := {P : Fin 16 // P.val ∈ pairs}

def physicalCut (P : PairMask) : Cut 2 :=
  ⟨axisSet P.val.val, (show ∀ P : PairMask, (axisSet P.val.val).card = 2 by decide) P⟩

def opposite (P : PairMask) : PairMask :=
  ⟨⟨15-P.val.val, by omega⟩,
    (show ∀ P : PairMask, 15-P.val.val ∈ pairs by decide) P⟩

def pairCode (P : PairMask) (w : Fin 81) : Code TC :=
  ⟨decode (cw P.val.val w.val),
    (show ∀ (P : PairMask) (w : Fin 81), TC (decode (cw P.val.val w.val)) by decide) P w⟩

theorem pairCode_spec (P : PairMask) (w : Fin 81) :
    (pairCode P w).val = decode (boundedSpec P.val.val w.val) := by
  simp [pairCode, boundedSpec, P.property, w.isLt, lookup_exact]

theorem graph_mix_actual : ∀ (P : PairMask) (w : Fin 81),
    mix (physicalCut P).val true (pairCode P w).val (pairCode (opposite P) w).val = decode w := by
  decide

/-- The lookup for any pair has exactly the indicated pair symbols. -/
theorem pairCode_coordinates : ∀ (P : PairMask) (w : Fin 81) (i : Fin 4),
    i ∈ (physicalCut P).val → (pairCode P w).val i = decode w i := by decide

theorem pairCode_complement : ∀ P : PairMask,
    (physicalCut (opposite P)).val = (physicalCut P).valᶜ := by decide

theorem project_bounded : ∀ (D : Fin 16) (w : Fin 81), project w.val D.val < 81 := by decide
theorem digit_project : ∀ (D : Fin 16) (w : Fin 81) (i : Fin 4),
    decode (project w.val D.val) i = if i ∈ axisSet D.val then decode w.val i else 0 := by decide

/-- Projected-word equality is equality on the selected positions. Only
the digit identity for one word is enumerated; pairs of words are not. -/
theorem project_iff_axes (D : Fin 16) (w z : Fin 81) :
    project w.val D.val = project z.val D.val ↔
      ∀ i ∈ axisSet D.val, decode w i = decode z i := by
  constructor
  · intro e i hi
    have h := congrArg (fun n => decode n i) e
    simpa [digit_project, hi] using h
  · intro eqn
    let u : Fin 81 := ⟨_,project_bounded D w⟩
    let v : Fin 81 := ⟨_,project_bounded D z⟩
    have f : decode u.val = decode v.val := by
      funext i
      change decode (project w.val D.val) i = decode (project z.val D.val) i
      by_cases hi : i ∈ axisSet D.val
      · simp [digit_project,hi,eqn i hi]
      · simp [digit_project,hi]
    exact (encode_decode u).symm.trans ((congrArg encode f).trans (encode_decode v))

theorem pairCode_word_bounded : ∀ (P : PairMask) (w : Fin 81),
    cw P.val.val w.val < 81 := by decide

theorem lookup_pair (P : PairMask) (w : Fin 81) (x : Code TC) :
    project w.val P.val.val = project (encode x.val) P.val.val ↔ pairCode P w = x := by
  have hx : encode x.val < 81 := encode_bound _
  let j : Fin 81 := ⟨encode x.val,hx⟩
  have h := project_iff_axes P.val w j
  change project w.val P.val.val = project j.val P.val.val ↔ _
  rw [h]
  constructor
  · intro e
    apply Subtype.ext
    apply (determines code_full) (pairCode P w).property x.property (physicalCut P).val (physicalCut P).property
    intro i hi
    exact (pairCode_coordinates P w i hi).trans ((e i hi).trans (congrFun (decode_encode x.val) i))
  · intro e i hi
    have h' := pairCode_coordinates P w i hi
    rw [e] at h'
    exact h'.symm.trans (congrFun (decode_encode x.val).symm i)

#print axioms graph_mix_actual
#print axioms pairCode_coordinates
#print axioms lookup_pair
end OACanonicalPairGraphIndex
