import CanonicalPairGraphIndex

noncomputable section
open OA9Third OAGeneralCuts OAGeneralRigidity OACanonicalCover
open OA9Third.TensorCleanGraph
namespace OACanonicalPairGraphIndex

theorem opposite_twice : ∀ P : PairMask, opposite (opposite P) = P := by decide

theorem encode_pairCode (P : PairMask) (z : Fin 81) :
    encode (pairCode P z).val = boundedSpec P.val.val z.val := by
  have he := encode_decode (⟨cw P.val.val z.val,pairCode_word_bounded P z⟩ : Fin 81)
  change encode (decode (cw P.val.val z.val)) = cw P.val.val z.val at he
  rw [show boundedSpec P.val.val z.val = cw P.val.val z.val by
    simp [boundedSpec,P.property,z.isLt,lookup_exact _ _ P.property z.isLt]]
  exact he

theorem forbidden_one (P : PairMask) (w r : Fin 81) :
    project w.val P.val.val = project (boundedSpec (15-P.val.val) r.val) P.val.val ↔
      pairCode P w = pairCode (opposite P) r := by
  have H := lookup_pair P w (pairCode (opposite P) r)
  rw [encode_pairCode] at H
  exact H

private theorem row_eq (P : PairMask) (x y : Code TC) (r : Fin 81)
    (eqn : mix (physicalCut P).val true x.val y.val = decode r) :
    x = pairCode P r := by
  apply Subtype.ext
  apply (determines code_full) x.property (pairCode P r).property (physicalCut P).val (physicalCut P).property
  intro i hi
  have h := congrFun eqn i
  simpa [mix,hi,pairCode_coordinates P r i hi] using h

/-- The exact test used by each finite certificate recognizes precisely
the forbidden columns of the genuine original opposite-cut row graph. -/
theorem forbidden_iff_not_good (R : W → ℤ) (a b c : Fin 81)
    (support : ∀ w, R w ≠ 0 ↔ w = decode a ∨ w = decode b ∨ w = decode c)
    (P : PairMask) (w : Fin 81) :
    forbiddenWith boundedSpec [a.val,b.val,c.val] P.val.val w.val = true ↔
      pairCode P w ∉ good (T:=TC) (physicalCut (opposite P)) R := by
  classical
  let U := ModErrors.support (intFlat (physicalCut (opposite P)) TC R)
  have mem (x : Code TC) : x ∉ good (T:=TC) (physicalCut (opposite P)) R ↔
      ∃ y : Code TC, (x,y) ∈ U := by
    simp [good,U,Finset.mem_image,Prod.exists]
  rw [mem]
  simp only [forbiddenWith, List.any_cons,Bool.or_eq_true,beq_iff_eq,List.any_nil,
    Bool.false_eq_true,or_false,forbidden_one]
  constructor
  · have lift (s : Fin 81) (ns : R (decode s) ≠ 0)
        (eqn : pairCode P w = pairCode (opposite P) s) :
        ∃ y : Code TC, (pairCode P w,y) ∈ U := by
      refine ⟨pairCode (opposite (opposite P)) s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      change R (mix (physicalCut (opposite P)).val true _ _) ≠ 0
      rw [eqn,graph_mix_actual]
      exact ns
    rintro (ha|hb|hc)
    · exact lift a ((support _).mpr <| Or.inl rfl) ha
    · exact lift b ((support _).mpr <| Or.inr <| Or.inl rfl) hb
    · exact lift c ((support _).mpr <| Or.inr <| Or.inr rfl) hc
  · rintro ⟨y,hy⟩
    have hn := (Finset.mem_filter.mp hy).2
    change R (mix (physicalCut (opposite P)).val true (pairCode P w).val y.val) ≠ 0 at hn
    rcases (support _).mp hn with ea|eb|ec
    · exact Or.inl (row_eq _ _ _ _ ea)
    · exact Or.inr (Or.inl (row_eq _ _ _ _ eb))
    · exact Or.inr (Or.inr (row_eq _ _ _ _ ec))

#print axioms forbidden_iff_not_good
end OACanonicalPairGraphIndex
