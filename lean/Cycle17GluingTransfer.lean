import Cycle17GluingIndex
/-! The exact transfer loss for a real cokernel-to-cokernel map on integral powers. -/
namespace Cycle17.GluingTransfer
open Cycle17.Gluing Cycle17.GluingSaturation Cycle17.GluingIndex
variable {n : ℕ}

def transfer (C M : End n) := C.range.mapQ (M.comp C).range M (by
  rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩)

abbrev representatives (C M : End n) := C.range.mkQ.comp M.ker.subtype

theorem range_representatives (C M : End n) :
    (representatives C M).range = (transfer C M).ker := by
  ext q
  obtain ⟨x,rfl⟩ := C.range.mkQ_surjective q
  change (∃ y : M.ker, C.range.mkQ y.val = C.range.mkQ x) ↔
    (M.comp C).range.mkQ (M x) = 0
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y,hy⟩
    have hh : y.val-x ∈ C.range := (Submodule.Quotient.eq _).mp hy
    obtain ⟨w,hw⟩ := hh
    refine ⟨-w, ?_⟩
    change M (C (-w)) = M x
    rw [map_neg,hw,map_neg,map_sub,(y.property : M y.val = 0),zero_sub,neg_neg]
  · rintro ⟨w,hw⟩
    change M (C w) = M x at hw
    refine ⟨⟨x-C w, by change M (x-C w) = 0; rw [map_sub,hw,sub_self]⟩, ?_⟩
    apply (Submodule.Quotient.eq _).mpr
    exact ⟨-w, by change C (-w) = x-C w-x; rw [map_neg]; abel⟩

theorem kernel_card (C M : End n) :
    Nat.card (transfer C M).ker = (Hit C M.ker).toAddSubgroup.relIndex M.ker.toAddSubgroup := by
  rw [← range_representatives, ← Nat.card_congr (representatives C M).quotKerEquivRange.toEquiv]
  have h : (representatives C M).ker = (Hit C M.ker).comap M.ker.subtype := by
    ext x
    change C.range.mkQ x.val = 0 ↔ x.val ∈ M.ker ∧ x.val ∈ C.range
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun hh => ⟨x.property,hh⟩, fun hh => hh.2⟩
  rw [h]
  rfl

/-- Formula for the order of the actual transfer kernel, without any
Smith witnesses, any finite-experiment assumption, or any range-order oracle. -/
theorem exact_transfer (A : End n) (d : ℤ) (hd : d ≠ 0) (p : ℕ) :
    let C := shift A d
    let M := A^p
    Nat.card (Pre C M.ker ⧸ GlueDen C M.ker) * Nat.card (transfer C M).ker =
      d.natAbs ^ Module.finrank ℤ M.ker := by
  dsimp only
  rw [kernel_card]
  exact exact_glue_index A d hd p

#print axioms range_representatives
#print axioms kernel_card
#print axioms exact_transfer
end Cycle17.GluingTransfer
