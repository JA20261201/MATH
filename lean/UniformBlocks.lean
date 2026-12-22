import RankSavingBlocks

/-! Clear the basis vectors first, then enlarge only the noncentral directions
to absorb interpolation denominators in the high coefficients. -/
noncomputable section
open Finset
namespace Saving

private lemma highSumInt {ι : Type} {l n : ℕ} (V : Fin l → Block ι n) (t : Term)
    (h : ∀ b k y z i, ∃ a : ℤ, piece t (V b) k y z i = a) :
    ∀ y z i, ∃ a : ℤ, coeffSet V t y z i = a := by
  intro y z i
  choose a ha using fun b k => h b k y z i
  exact ⟨∑ b, ∑ k, a b k, by simp [coeffSet,together,ha]⟩

set_option maxHeartbeats 1000000 in
theorem uniformBlocks {ι : Type} [Fintype ι] [DecidableEq ι] {l n : ℕ} {T : Ten ι}
    (t : rationalDiag T) (dim : Fintype.card ι = l*(n+2)) :
    ∃ V : Fin l → Block ι n, matchesTarget V T ∧
      (∀ b k, (V b).b k = (k.val:ℂ)) ∧
      (∀ b i, ∃ z : ℤ, (V b).j i = z) ∧
      (∀ b k i, ∃ z : ℤ, (V b).f k i = z) ∧
      (∀ y z i, ∃ a : ℤ, coeffSet V .h0 y z i = a) ∧
      (∀ y z i, ∃ a : ℤ, coeffSet V .h1 y z i = a) := by
  obtain ⟨v,d,_,_,tv⟩ := t
  let e : (Fin l × Option (Fin (n+1))) ≃ ι := Fintype.equivOfCardEq (by simp [dim])
  obtain ⟨a,ha,ia⟩ := clearRat (fun p : ι × ι => v p.1 p.2)
  choose u hu using (fun j i => ia (j,i))
  have eu (j i : ι) : (a:ℂ)*v j i = u j i := by exact_mod_cast hu j i
  let D (j : ι) := d j / a^3
  choose w hw using (fun b => rationalWeights n (D (e (b,none))))
  obtain ⟨c,hc,ic⟩ := clearRat (fun p : Fin l × Fin (n+1) => w p.1 p.2)
  choose m hm using (fun b k => ic (b,k))
  have em (b k) : (c:ℂ)*w b k = m b k := by exact_mod_cast hm b k
  let J (b : Fin l) := u (e (b,none))
  let F (b : Fin l) (k : Fin (n+1)) := u (e (b,some k))
  let V : Fin l → Block ι n := fun b =>
    ⟨fun i => J b i, fun k i => (c:ℂ)*F b k i,
      fun k => (D (e (b,some k)):ℂ)/c^3, D (e (b,none)),
      fun k => nodes n k, fun k => w b k, hw b⟩
  refine ⟨V,?_,fun b k => by simp [V,nodes],fun b i => ⟨J b i,rfl⟩,
    fun b k i => ⟨(c:ℤ)*F b k i,by simp [V]⟩,highSumInt V .h0 ?_, highSumInt V .h1 ?_⟩
  · intro y z i
    rw [tv,← e.sum_comp,Fintype.sum_prod_type]
    simp only [Fintype.sum_option,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_ratCast]
    apply sum_congr rfl
    intro b _
    simp only [V,Block.target,cubeC,D,J,F,←eu]
    push_cast
    congr 1
    · field_simp
    apply sum_congr rfl
    intro k _
    field_simp
  · intro b k y z i
    refine ⟨m b k*J b z*(J b i*F b k y+F b k i*J b y-k.val*c*F b k i*F b k y),?_⟩
    simp only [V,piece,Block.h0,nodes,Int.cast_mul,Int.cast_sub,Int.cast_add,
      Int.cast_natCast,Rat.cast_natCast,←em]
    ring
  intro b k y z i
  refine ⟨m b k*J b z*c*F b k i*F b k y,?_⟩
  simp only [V,piece,Block.h1,Int.cast_mul,Int.cast_natCast,←em]
  ring

end Saving
end
#print axioms Saving.uniformBlocks
