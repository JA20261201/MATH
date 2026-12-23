import CHResidual

/-! Row minimization in the proof of Bourneuf et al., arXiv:2611.32872. -/
open Finset
open scoped Classical
noncomputable section
namespace CH.SNC

variable {α : Type*} [DecidableEq α] {G : α → α → Prop} {V U : Finset α}
  {H K : α → Finset α} {i z : α}

private theorem change_row (h : Ext G V H) (_hi : i ∈ V) {T : Finset α}
    (s : reach G V {i} ⊆ T) (a : Allowed V H i T) :
    Ext G V (fun j => if j = i then T else H j) := by
  constructor
  · intro j hj
    split
    · exact a.1
    · exact h.sub _ hj
  · intro j hj
    split
    · next e => subst j; exact s
    · exact h.big _ hj
  · intro x hx y hy
    by_cases e : x = i <;> by_cases f : y = i
    · exact fun _ _ => e.trans f.symm
    · subst x
      simp only [ite_eq_right f]
      exact fun b c => a.2 _ b c
    · subst y
      simp only [ite_eq_right e]
      exact fun b c => (a.2 _ c b).symm
    · simp only [ite_eq_right e, ite_eq_right f]
      exact h.asym _ hx _ hy

private theorem one_row (G : α → α → Prop) (H : α → Finset α)
    (hi : i ∈ V) (T : Finset α)
    (m : total G V H ≤ total G V (fun j => if j = i then T else H j)) :
    (bd G V (H i)).card ≤ (bd G V T).card := by
  unfold total at m
  rw [← sum_erase_add _ _ hi, ← sum_erase_add V (fun j =>
    (bd G V (if j = i then T else H j)).card) hi, ite_eq_left rfl] at m
  have eq : (∑ j ∈ V.erase i, (bd G V (if j = i then T else H j)).card) =
      ∑ j ∈ V.erase i, (bd G V (H j)).card := by
    apply sum_congr rfl
    intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1]
  rw [eq] at m
  exact Nat.le_of_add_le_add_left m

theorem minimize (o : Oriented G V) :
    ∃ H, Ext G V H ∧ Saturated G V H ∧ ∀ K, Ext G V K → total G V H ≤ total G V K := by
  have ex : ∃ n, ∃ H, Ext G V H ∧ total G V H = n := ⟨_,_,initial o,rfl⟩
  obtain ⟨H,h,e⟩ := Nat.find_spec ex
  have m (K) (k : Ext G V K) : total G V H ≤ total G V K :=
    e.le.trans (Nat.find_min' ex ⟨K,k,rfl⟩)
  exact ⟨H,h, fun i hi T s a => one_row G H hi T
    (m _ (change_row h hi ((h.big _ hi).trans s) a)),m⟩

structure Grow (V U : Finset α) (z : α) (H K : α → Finset α) : Prop where
  inc : ∀ i ∈ V, H i ⊆ K i
  fixed : ∀ i ∈ V, i ∉ U → K i = H i
  add : ∀ i ∈ U, z ∈ K i

/-- Enlarge rows indexed by U, forcing the column z. Other rows stay fixed. -/
theorem next_ext (h : Ext G V H) (s : Saturated G V H) (hz : z ∈ V)
    (u : U ⊆ V) (d : Disjoint (H z) U) :
    ∃ K, Ext G V K ∧ Saturated G V K ∧ Grow V U z H K ∧
      ∀ i ∈ U, ∀ T, H i ⊆ T → z ∈ T → T ⊆ K i →
        (bd G V (K i)).card ≤ (bd G V T).card := by
  let J := fun i => if i ∈ U then insert z (H i) else H i
  have gj : Grow V U z H J := by
    constructor
    · intro i _
      unfold J
      split
      · exact subset_insert _ _
      · exact Subset.rfl
    · intro i _ ni
      exact ite_eq_right ni
    · intro i hi
      simp [J,hi]
  have recur (v w : α) (l : w ∈ J v) : w ∈ H v ∨ (w = z ∧ v ∈ U) := by
    unfold J at l
    split at l
    · next a => exact (mem_insert.mp l).elim (fun e => .inr ⟨e,a⟩) .inl
    · exact .inl l
  have ej : Ext G V J := by
    refine ⟨?_,fun i hi => (h.big i hi).trans (gj.inc i hi),?_⟩
    · intro i hi j hj
      rcases recur i j hj with a|⟨e,_⟩
      · exact h.sub i hi a
      · exact e.symm ▸ hz
    · intro i hi j hj a b
      rcases recur i j a with c|⟨e,iu⟩ <;> rcases recur j i b with f|⟨g,ju⟩
      · exact h.asym i hi j hj c f
      · subst i
        exact (disjoint_left.mp d c ju).elim
      · subst j
        exact (disjoint_left.mp d f iu).elim
      · exact g.trans e.symm
  have ex : ∃ n, ∃ K, Ext G V K ∧ Grow V U z H K ∧ total G V K = n := ⟨_,J,ej,gj,rfl⟩
  obtain ⟨K,k,g,eq⟩ := Nat.find_spec ex
  have mn (i : α) (iu : i ∈ U) (T : Finset α) (ht : H i ⊆ T) (zt : z ∈ T)
      (a : Allowed V K i T) :
      (bd G V (K i)).card ≤ (bd G V T).card := by
    let L := fun j => if j = i then T else K j
    have el : Ext G V L := change_row k (u iu) ((h.big i (u iu)).trans ht) a
    have gl : Grow V U z H L := by
      constructor
      · intro j hj
        unfold L
        split
        · next e => subst j; exact ht
        · exact g.inc _ hj
      · intro j hj jn
        rw [show L j = K j from ite_eq_right (fun e : j = i => jn (e.symm ▸ iu)),g.fixed j hj jn]
      · intro j ju
        unfold L
        split
        · exact zt
        · exact g.add j ju
    exact one_row G K (u iu) T (eq.le.trans (Nat.find_min' ex ⟨L,el,gl,rfl⟩))
  refine ⟨K,k,?_,g,?_⟩
  · intro i hi T t a
    by_cases iu : i ∈ U
    · exact mn i iu T ((g.inc i hi).trans t) (t (g.add i iu)) a
    rw [g.fixed i hi iu] at t ⊢
    exact s i hi T t ⟨a.1,fun j hj ji => a.2 j hj (g.inc j (a.1 hj) ji)⟩
  · intro i iu T ht zt tk
    exact mn i iu T ht zt ⟨tk.trans (k.sub _ (u iu)),fun j hj =>
      k.asym i (u iu) j (k.sub i (u iu) (tk hj)) (tk hj)⟩

end CH.SNC

#print axioms CH.SNC.minimize
#print axioms CH.SNC.next_ext
