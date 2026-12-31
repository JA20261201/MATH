import CanonicalCover
noncomputable section
open OAGeneralCuts OA9Third OACanonicalCover
namespace OACanonicalBlend
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

def joinWord (P : ℕ) (w v : W) : W :=
  fun i => if sel P i.val then w i else v i

def part (P : ℕ) (w : W) : ℕ :=
  (if sel P 0 then (w 0).val else 0)*27 +
  (if sel P 1 then (w 1).val else 0)*9  +
  (if sel P 2 then (w 2).val else 0)*3  +
  (if sel P 3 then (w 3).val else 0)

theorem project_part : ∀ (P : Fin 16) (w : Fin 81),
    project w.val P.val = part P.val (decode w.val) := by
  intro P w
  rw [project_exact _ _ P.isLt w.isLt]
  simp [projectSpec, pd, part, decode, ite_mul]

theorem complement_sel : ∀ (P : Fin 16) (i : Fin 4),
    sel (15-P.val) i.val = !(sel P.val i.val) := by decide

/-- Boolean bitmask arithmetic is decoded into the actual four tensor
coordinates, with neither unbounded enumeration nor an unchecked oracle. -/
theorem decode_blend (P : Fin 16) (w v : Fin 81) :
    decode (blend w.val v.val P.val) = joinWord P.val (decode w.val) (decode v.val) := by
  let C : Fin 16 := ⟨15-P.val,by omega⟩
  suffices e : blend w.val v.val P.val = encode (joinWord P.val (decode w.val) (decode v.val)) from
    (congrArg decode e).trans (decode_encode _)
  unfold blend
  rw [project_part P w, show project v.val (15-P.val) = part (15-P.val) (decode v.val) from
    project_part C v]
  simp only [part,encode,joinWord]
  have e0 := complement_sel P 0
  have e1 := complement_sel P 1
  have e2 := complement_sel P 2
  have e3 := complement_sel P 3
  change sel (15-P.val) 0 = _ at e0
  change sel (15-P.val) 1 = _ at e1
  change sel (15-P.val) 2 = _ at e2
  change sel (15-P.val) 3 = _ at e3
  rw [e0,e1,e2,e3]
  by_cases a : sel P.val 0 <;> by_cases b : sel P.val 1 <;>
    by_cases c : sel P.val 2 <;> by_cases d : sel P.val 3 <;>
    simp [a,b,c,d] <;> omega
#print axioms decode_blend
end OACanonicalBlend
