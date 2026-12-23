import CHMatching
import CHSaturate
import CHTournament

/-!
# Saturated extensions do not gain total boundary on taking residuals

Bourneuf, Charbit, Coulomb and Thomassé, arXiv:2611.32872, Theorem 1.
The measure for the induction counts ordered missing entries in the rows.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.SNC

variable {α : Type*} [DecidableEq α] {G : α → α → Prop} {V U : Finset α}
  {H K : α → Finset α} {i z : α}

private theorem rmono (G : α → α → Prop) (g : Grow V U z H K) (x : α) :
    res G V H x ⊆ res G V K x := by
  intro y hy
  obtain ⟨yv,cond⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨yv,fun u hu ux => g.inc u hu (cond u hu ux)⟩

/-- Submodularity lets us cut a candidate T down to the old residual without
increasing its boundary. -/
private theorem interval (h : Ext G V H) (s : Saturated G V H)
    (k : Ext G V K) (inc : ∀ i ∈ V, H i ⊆ K i) {x : α} {T : Finset α}
    (a : res G V H x ⊆ T) (b : T ⊆ res G V K x) :
    (bd G V (res G V H x)).card ≤ (bd G V T).card := by
  induction eqn : T.card using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    by_cases sub : T ⊆ res G V H x
    · rw [Subset.antisymm sub a]
    have tv := b.trans (rsub _ _ _ _)
    obtain ⟨y,yt,yr⟩ := Set.not_subset.mp (show ¬ (T : Set α) ⊆ ↑(res G V H x) from sub)
    have ny : ¬ ∀ u ∈ V, x ∈ reach G V {u} → y ∈ H u :=
      fun e => yr (mem_filter.mpr ⟨tv yt,e⟩)
    push Not at ny
    obtain ⟨u,hu,ux,ny⟩ := ny
    have below : res G V H x ⊆ T ∩ H u := by
      exact subset_inter a (fun _ hv => (mem_filter.mp hv).2 u hu ux)
    have lt : (T ∩ H u).card < n := by
      rw [← eqn]
      exact card_lt_card ⟨inter_subset_left,fun e => ny (mem_inter.mp (e yt)).2⟩
    have sm := ih _ lt below (inter_subset_left.trans b) rfl
    have uk : T ∪ H u ⊆ K u :=
      union_subset (fun _ hv => (mem_filter.mp (b hv)).2 u hu ux) (inc u hu)
    have large := s u hu (T ∪ H u) subset_union_right
      ⟨uk.trans (k.sub _ hu),fun v hv vu =>
        k.asym u hu v (k.sub u hu (uk hv)) (uk hv) (inc v (k.sub u hu (uk hv)) vu)⟩
    have := submod G tv (h.sub u hu)
    omega

private theorem aggregate (a b c d : α → ℕ) (us : U ⊆ V)
    (f : α → α) (inj : Set.InjOn f (↑U : Set α)) (sub : ∀ i ∈ U, f i ∈ V)
    (nonneg : ∀ i ∈ V, a i ≤ b i) (hold : ∀ i ∈ V, i ∉ U → d i = c i)
    (step : ∀ i ∈ U, a (f i) + d i ≤ b (f i) + c i) :
    (∑ i ∈ V, a i) + (∑ i ∈ V, d i) ≤ (∑ i ∈ V, b i) + ∑ i ∈ V, c i := by
  let cost := fun x => b x - a x
  have e : (∑ i ∈ V, cost i) + (∑ i ∈ V, a i) = ∑ i ∈ V, b i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i hi => Nat.sub_add_cancel (nonneg i hi))
  have le : (∑ i ∈ U, d i) ≤ (∑ i ∈ V, cost i) + ∑ i ∈ U, c i := by
    calc
      _ ≤ ∑ i ∈ U, (cost (f i) + c i) := by
        refine sum_le_sum fun i hi => ?_
        have := step i hi
        unfold cost
        omega
      _ = (∑ i ∈ U.image f, cost i) + ∑ i ∈ U, c i := by rw [sum_image inj,sum_add_distrib]
      _ ≤ _ := Nat.add_le_add_right (sum_le_sum_of_subset (image_subset_iff.mpr sub)) _
  have eq : (∑ i ∈ V \ U, d i) = ∑ i ∈ V \ U, c i :=
    sum_congr rfl fun i hi => hold i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  have ec := sum_sdiff us (f := c)
  have ed := sum_sdiff us (f := d)
  omega

/-- An increase at a forced row is paid for by the increase at its matched
residual row. Distinct forced rows use distinct matched rows. -/
theorem potential (h : Ext G V H) (s : Saturated G V H) :
    total G V (res G V H) ≤ total G V H := by
  induction eqn : (∑ i ∈ V, (V \ H i).card) using Nat.strong_induction_on generalizing H with
  | ind n ih =>
    by_cases full : ∀ i ∈ V, ∀ j ∈ V, j ∈ H i ∨ i ∈ H j
    · exact tournament h full
    push Not at full
    obtain ⟨z,hz,y,hy,ny,nz⟩ := full
    let U := V.filter (fun i => i ∉ H z ∧ z ∉ H i)
    have us : U ⊆ V := filter_subset _ _
    have dis : Disjoint (H z) U := disjoint_left.mpr fun _ a b => (mem_filter.mp b).2.1 a
    have yu : y ∈ U := mem_filter.mpr ⟨hy,ny,nz⟩
    obtain ⟨K,k,ks,g,mn⟩ := next_ext h s hz us dis
    have smaller : (∑ i ∈ V, (V \ K i).card) < n := by
      rw [← eqn]
      have sub (i : α) (hi : i ∈ V) : V \ K i ⊆ V \ H i := by
        intro a ha
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,fun b => (mem_sdiff.mp ha).2 (g.inc i hi b)⟩
      exact sum_lt_sum (fun i hi => card_le_card (sub i hi))
        ⟨y,hy,card_lt_card ⟨sub y hy,fun e =>
          (mem_sdiff.mp (e (mem_sdiff.mpr ⟨hz,nz⟩))).2 (g.add _ yu)⟩⟩
    have down := ih _ smaller k ks rfl
    have sat_z (T : Finset α) (t : T ⊆ U) :
        (bd G V (H z)).card ≤ (bd G V (H z ∪ T)).card := by
      apply s z hz _ subset_union_left
      refine ⟨union_subset (h.sub _ hz) (t.trans us),?_⟩
      intro i hi zi
      rcases mem_union.mp hi with a|b
      · exact h.asym z hz i (h.sub _ hz a) a zi
      · exact ((mem_filter.mp (t b)).2.2 zi).elim
    obtain ⟨f,inj,matchf⟩ := boundary_matching (h.sub _ hz) us dis sat_z
    have fs (u : α) (hu : u ∈ U) : f u ∈ V := (mem_filter.mp (matchf u hu).1).1
    have cost : total G V (res G V H) + total G V K ≤
        total G V (res G V K) + total G V H := by
      refine aggregate (fun i => (bd G V (res G V H i)).card)
        (fun i => (bd G V (res G V K i)).card)
        (fun i => (bd G V (H i)).card) (fun i => (bd G V (K i)).card)
        us f inj fs (fun i _ => interval h s k g.inc (rmono G g i) Subset.rfl)
        (fun i hi ni => by rw [g.fixed i hi ni]) ?_
      intro i hi
      obtain ⟨step,outside⟩ := matchf i hi
      have hit : z ∈ res G V K (f i) := by
        refine mem_filter.mpr ⟨hz,?_⟩
        intro j hj e
        by_cases inH : z ∈ H j
        · exact g.inc j hj inH
        have nj : j ∉ H z :=
          fun a => outside (reach_mono G V (singleton_subset_iff.mpr a) e)
        exact g.add j (mem_filter.mpr ⟨hj,nj,inH⟩)
      have lk : res G V K (f i) ⊆ K i := fun _ e => (mem_filter.mp e).2 i (us hi) step
      have lh : res G V H (f i) ⊆ H i := fun _ e => (mem_filter.mp e).2 i (us hi) step
      have a := interval h s k g.inc (subset_inter (rmono G g (f i)) lh) inter_subset_left
      have b := mn i hi (res G V K (f i) ∪ H i) subset_union_right (mem_union_left _ hit)
        (union_subset lk (g.inc i (us hi)))
      have := submod G (rsub G V K (f i)) (h.sub i (us hi))
      omega
    omega

end CH.SNC

#print axioms CH.SNC.potential
