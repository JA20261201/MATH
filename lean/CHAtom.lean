import CHBase

open Finset
open scoped Classical
noncomputable section
namespace CH
variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {V S T B C : Finset α} {r : ℕ}

/-- The translated minimum cuts have common order `h`, internal degree `a`,
and boundary size `κ`. The `incoming` field counts vertices in all blocks
whose external boundary contains a given vertex. -/
structure Blocks (R : α → α → Prop) (V : Finset α) (r : ℕ) where
  parts : Finset (Finset α)
  h : ℕ
  a : ℕ
  κ : ℕ
  hp : 0 < h
  hle : 2 * h + κ ≤ V.card
  kdiv : h ∣ κ
  vdiv : h ∣ V.card
  deg : r ≤ κ + a
  part : ∀ J ∈ parts, J ⊆ V ∧ J.card = h ∧ VT R J ∧ Reg R J a ∧ (bd R V J).card = κ
  disj : ∀ J ∈ parts, ∀ K ∈ parts, J ≠ K → Disjoint J K
  cover : ∀ v ∈ V, ∃ J ∈ parts, v ∈ J
  incoming : ∀ v ∈ V, ((parts.filter (fun J => v ∈ bd R V J)).biUnion id).card = κ
  lower : ∀ T ⊆ V, T.Nonempty → (reach R V T).card < V.card → κ ≤ (bd R V T).card
  lower_rev : ∀ T ⊆ V, T.Nonempty → (reach (flip R) V T).card < V.card → κ ≤ (bd (flip R) V T).card

private theorem lexChoice {ι : Type*} (p : ι → Prop) (f g : ι → ℕ) (hp : ∃ i, p i) :
    ∃ i, p i ∧ (∀ j, p j → f i ≤ f j) ∧
      (∀ j, p j → f j = f i → g i ≤ g j) := by
  classical
  have hf : ∃ n, ∃ i, p i ∧ f i = n := by
    obtain ⟨i, hi⟩ := hp
    exact ⟨_, i, hi, rfl⟩
  have hg : ∃ n, ∃ i, p i ∧ f i = Nat.find hf ∧ g i = n := by
    obtain ⟨i, hi, fi⟩ := Nat.find_spec hf
    exact ⟨_, i, hi, fi, rfl⟩
  obtain ⟨i, hi, fi, gi⟩ := Nat.find_spec hg
  refine ⟨i, hi, ?_, ?_⟩
  · intro j hj
    rw [fi]
    exact Nat.find_min' hf ⟨_, hj, rfl⟩
  · intro j hj fj
    rw [gi]
    exact Nat.find_min' hg ⟨_, hj, fj.trans fi, rfl⟩

private theorem sum_indicator_card {τ : Type*} (S : Finset τ) (f : τ → Prop) [DecidablePred f] :
      (∑ v ∈ S, if f v then (1:ℕ) else 0) = (S.filter f).card := by
    rw [← sum_filter]
    simp

private theorem incCount {ι α : Type*} [DecidableEq α] (P : Finset ι) (V : Finset α)
    (Y : ι → Finset α) {a b : ℕ} (hY : ∀ i ∈ P, Y i ⊆ V)
    (ha : ∀ i ∈ P, (Y i).card = a)
    (hb : ∀ v ∈ V, (P.filter fun i => v ∈ Y i).card = b) :
    P.card * a = V.card * b := by
  calc
    P.card * a = ∑ i ∈ P, ∑ v ∈ V, if v ∈ Y i then (1:ℕ) else 0 := by
      symm
      apply sum_const_nat
      intro i hi
      rw [sum_indicator_card V (fun v => v ∈ Y i), filter_mem_eq_inter, inter_eq_right.mpr (hY i hi), ha i hi]
    _ = V.card * b := by
      rw [sum_comm]
      apply sum_const_nat
      intro v hv
      rw [sum_indicator_card P (fun i => v ∈ Y i), hb v hv]

private theorem inc_trans {α : Type*} [DecidableEq α] (P : Finset (Finset α))
    (V : Finset α) (Y : Finset α → Finset α) (hV : V.Nonempty)
    (htrans : ∀ x ∈ V, ∀ y ∈ V, ∃ e : Equiv.Perm α, e x = y ∧
        ∀ J ∈ P, J.image e ∈ P ∧ (Y J).image e = Y (J.image e)) :
    ∃ k, ∀ v ∈ V, (P.filter fun J => v ∈ Y J).card = k := by
  have le (x : α) (hx : x ∈ V) (y : α) (hy : y ∈ V) :
      (P.filter fun J => x ∈ Y J).card ≤ (P.filter fun J => y ∈ Y J).card := by
    obtain ⟨e, rfl, he⟩ := htrans x hx y hy
    refine card_le_card_of_injOn (image e) ?_ (image_injective e.injective).injOn
    intro J hJ
    obtain ⟨hJ, hxJ⟩ := mem_filter.mp hJ
    obtain ⟨hJP, hyJ⟩ := he J hJ
    exact mem_filter.mpr ⟨hJP, hyJ ▸ mem_image_of_mem e hxJ⟩
  obtain ⟨v, hv⟩ := hV
  exact ⟨_, fun x hx => Nat.le_antisymm (le x hx v hv) (le v hv x hx)⟩

private def Valid (R : α → α → Prop) (V J : Finset α) : Prop :=
  J ⊆ V ∧ J.Nonempty ∧ (reach R V J).card < V.card

private def LeastCut (R : α → α → Prop) (V : Finset α) (h κ : ℕ) : Prop :=
  ∀ J, Valid R V J →
    κ ≤ (bd R V J).card ∧ ((bd R V J).card = κ → h ≤ J.card)

private def Auto (R : α → α → Prop) (V : Finset α) (e : Equiv.Perm α) : Prop :=
  (∀ v, e v ∈ V ↔ v ∈ V) ∧ ∀ u ∈ V, ∀ v ∈ V, R (e u) (e v) ↔ R u v

variable {e : Equiv.Perm α} {h κ : ℕ}

private theorem mem_image_perm (e : Equiv.Perm α) (x : α) (J : Finset α) :
    e x ∈ J.image e ↔ x ∈ J := by
  simp

private theorem Auto.reach_image (a : Auto R V e) (s : S ⊆ V) :
    (reach R V S).image e = reach R V (S.image e) := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [mem_image_perm, reach, reach, mem_filter, mem_filter, a.1, mem_image_perm]
  apply and_congr_right
  intro hx
  apply or_congr_right
  constructor
  · rintro ⟨u, hu, hr⟩
    exact ⟨e u, mem_image_of_mem e hu, (a.2 u (s hu) x hx).mpr hr⟩
  · rintro ⟨w, hw, hr⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    exact ⟨u, hu, (a.2 u (s hu) x hx).mp hr⟩

private theorem Auto.bd_image (a : Auto R V e) (s : S ⊆ V) :
    (bd R V S).image e = bd R V (S.image e) := by
  unfold bd
  rw [image_sdiff _ _ e.injective, a.reach_image s]

private theorem Auto.out_image (a : Auto R V e) (s : S ⊆ V) {x : α} (hx : x ∈ S) :
    (out R S x).image e = out R (S.image e) (e x) := by
  ext y
  obtain ⟨v, rfl⟩ := e.surjective y
  rw [mem_image_perm, out, out, mem_filter, mem_filter, mem_image_perm]
  exact and_congr_right fun hv => (a.2 x (s hx) v (s hv)).symm

omit [DecidableEq α] in
private theorem Auto.rev (a : Auto R V e) : Auto (flip R) V e :=
  ⟨a.1, fun x hx y hy => a.2 y hy x hx⟩

private theorem Auto.valid (a : Auto R V e) (s : Valid R V S) :
    Valid R V (S.image e) := by
  refine ⟨image_subset_iff.mpr fun v hv => (a.1 v).mpr (s.1 hv), s.2.1.image e, ?_⟩
  rw [← a.reach_image s.1, card_image_of_injective _ e.injective]
  exact s.2.2

-- The exterior of a minimum cut is a minimum cut in the reverse direction.
private theorem atom_extent (s : Valid R V S)
    (l : LeastCut (flip R) V S.card (bd R V S).card) :
    2 * S.card + (bd R V S).card ≤ V.card := by
  let L := V \ reach R V S
  have sub : L ⊆ V := sdiff_subset
  have hc : L.card = V.card - (reach R V S).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have d : Gap (flip R) L S := by
    apply Gap.rev
    constructor
    · apply disjoint_left.mpr
      intro x hx hxL
      exact (mem_sdiff.mp hxL).2 (mem_filter.mpr ⟨s.1 hx, Or.inl hx⟩)
    · intro u hu v hv hr
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨sub hv, Or.inr ⟨u, hu, hr⟩⟩)
  have hl := gap_card sub s.1 d
  have hS := bd_card R s.1
  have hL := bd_card (flip R) sub
  have hn := card_pos.mpr s.2.1
  have hv := s.2.2
  obtain ⟨he,he'⟩ := l L ⟨sub, card_pos.mp (by omega), by omega⟩
  have := he' (by omega)
  omega

-- If two atoms meet, submodularity makes their intersection a minimum cut.
private theorem atom_eq (s : Valid R V S) (t : Valid R V T)
    (l : LeastCut R V h κ) (hs : S.card = h) (ht : T.card = h)
    (bs : (bd R V S).card = κ) (bt : (bd R V T).card = κ)
    (hle : 2*h + κ ≤ V.card) (hi : (S ∩ T).Nonempty) : S = T := by
  have si : S ∩ T ⊆ V := Subset.trans inter_subset_left s.1
  have su : S ∪ T ⊆ V := union_subset s.1 t.1
  have hr : reach R V (S ∩ T) ⊆ reach R V S := by
    intro x hx
    obtain ⟨hv, hxs | ⟨p, hp, hpx⟩⟩ := mem_filter.mp hx
    · exact mem_filter.mpr ⟨hv, Or.inl (mem_inter.mp hxs).1⟩
    · exact mem_filter.mpr ⟨hv, Or.inr ⟨p,(mem_inter.mp hp).1,hpx⟩⟩
  obtain ⟨li, li'⟩ := l _ ⟨si, hi, lt_of_le_of_lt (card_le_card hr) s.2.2⟩
  have lu : κ ≤ (bd R V (S ∪ T)).card := by
    by_cases q : (reach R V (S ∪ T)).card < V.card
    · exact (l _ ⟨su, s.2.1.mono subset_union_left, q⟩).1
    have := bd_card R su
    have := card_union_add_card_inter S T
    omega
  have hsub := submod R s.1 t.1
  have hsize := li' (by omega)
  exact (eq_of_subset_of_card_le inter_subset_left (by omega : S.card ≤ (S ∩ T).card)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (by omega))

-- Double-count incidences (J,v) with v in the external boundary of J.
private theorem partition_count {P : Finset (Finset α)}
    (t : VT R V) (hv : V.Nonempty)
    (sub : ∀ J ∈ P, J ⊆ V) (sizes : ∀ J ∈ P, J.card = h)
    (boundary : ∀ J ∈ P, (bd R V J).card = κ)
    (di : ∀ J ∈ P, ∀ K ∈ P, (J ∩ K).Nonempty → J = K)
    (cover : ∀ v ∈ V, ∃ J ∈ P, v ∈ J)
    (closed : ∀ e : Equiv.Perm α, Auto R V e → ∀ J ∈ P, J.image e ∈ P) :
    h ∣ κ ∧ h ∣ V.card ∧
      ∀ v ∈ V, ((P.filter (fun J => v ∈ bd R V J)).biUnion id).card = κ := by
  have count {Q : Finset (Finset α)} (q : Q ⊆ P) : (Q.biUnion id).card = Q.card * h := by
    have hdis : (↑Q : Set (Finset α)).PairwiseDisjoint id :=
      Finset.pairwiseDisjoint_iff.mpr fun {i} hi {j} hj => di i (q hi) j (q hj)
    rw [card_biUnion hdis]
    exact sum_const_nat fun J hJ => sizes J (q hJ)
  have uni : P.biUnion id = V := by
    apply Subset.antisymm
    · exact biUnion_subset.mpr fun J hJ => sub J hJ
    · exact fun v h => mem_biUnion.mpr (cover v h)
  have cv : V.card = P.card * h := uni ▸ count (Subset.refl P)
  have np : 0 < P.card := by
    obtain ⟨x,hx⟩ := hv
    obtain ⟨J,hJ,_⟩ := cover x hx
    exact card_pos.mpr ⟨J,hJ⟩
  obtain ⟨k,hk⟩ := inc_trans P V (bd R V) hv (by
    intro x hx y hy
    obtain ⟨e,eq,mem,rel⟩ := t x hx y hy
    have he : Auto R V e := ⟨mem,rel⟩
    exact ⟨e, eq, fun J hJ => ⟨closed e he J hJ, he.bd_image (sub J hJ)⟩⟩)
  have eqn := incCount P V (bd R V)
    (fun _ _ => Subset.trans sdiff_subset (filter_subset _ _)) boundary hk
  rw [cv, Nat.mul_assoc] at eqn
  have hkappa := Nat.eq_of_mul_eq_mul_left np eqn
  refine ⟨⟨k, hkappa⟩, ⟨P.card, cv.trans (Nat.mul_comm _ _)⟩, ?_⟩
  intro v hv'
  rw [count (filter_subset _ _), hk v hv', hkappa, Nat.mul_comm]

private theorem makeBlocks (t : VT R V) (g : Reg R V r) (s : Valid R V S)
    (l : LeastCut R V S.card (bd R V S).card)
    (lr : LeastCut (flip R) V S.card (bd R V S).card) : Nonempty (Blocks R V r) := by
  have le := atom_extent s lr
  -- All atoms in this direction form a single orbit by transitivity and disjointness.
  let P := V.powerset.filter fun J =>
    Valid R V J ∧ J.card = S.card ∧ (bd R V J).card = (bd R V S).card
  have data (J : Finset α) (hj : J ∈ P) :
      Valid R V J ∧ J.card = S.card ∧ (bd R V J).card = (bd R V S).card :=
    (mem_filter.mp hj).2
  have hS : S ∈ P := mem_filter.mpr ⟨mem_powerset.mpr s.1, s, rfl, rfl⟩
  have closed (e : Equiv.Perm α) (a : Auto R V e) (J : Finset α) (hj : J ∈ P) :
      J.image e ∈ P := by
    obtain ⟨hj',hw,hb⟩ := data J hj
    have sj := a.valid hj'
    refine mem_filter.mpr ⟨mem_powerset.mpr sj.1, sj, ?_, ?_⟩
    · exact (card_image_of_injective _ e.injective).trans hw
    · rw [← a.bd_image hj'.1, card_image_of_injective _ e.injective, hb]
  have di (J : Finset α) (hj : J ∈ P) (K : Finset α) (hk : K ∈ P)
      (hi : (J ∩ K).Nonempty) : J = K := by
    obtain ⟨j,js,jb⟩ := data J hj
    obtain ⟨k,ks,kb⟩ := data K hk
    exact atom_eq j k l js ks jb kb le hi
  have acts (J : Finset α) (hj : J ∈ P) (K : Finset α) (hk : K ∈ P)
      (x : α) (hx : x ∈ J) (y : α) (hy : y ∈ K) :
      ∃ e : Equiv.Perm α, e x = y ∧ Auto R V e ∧ J.image e = K := by
    obtain ⟨e,rfl,mv,rel⟩ := t x ((data J hj).1.1 hx) y ((data K hk).1.1 hy)
    have he : Auto R V e := ⟨mv,rel⟩
    exact ⟨e,rfl,he,di _ (closed _ he J hj) K hk
      ⟨e x, mem_inter.mpr ⟨mem_image_of_mem e hx, hy⟩⟩⟩
  have vt (J : Finset α) (hj : J ∈ P) : VT R J := by
    intro x hx y hy
    obtain ⟨e,xy,he,fix⟩ := acts J hj J hj x hx y hy
    have j := (data J hj).1.1
    exact ⟨e,xy,fun v => by
      have := mem_image_perm e v J
      rw [fix] at this
      exact this, fun u hu v hv => he.2 u (j hu) v (j hv)⟩
  obtain ⟨a,ga⟩ := (vt S hS).reg
  obtain ⟨x,hx⟩ := s.2.1
  have reg (J : Finset α) (hj : J ∈ P) : Reg R J a := by
    intro y hy
    obtain ⟨e, rfl, he, rfl⟩ := acts S hS J hj x hx y hy
    rw [← he.out_image s.1 hx, ← he.rev.out_image s.1 hx,
      card_image_of_injective _ e.injective, card_image_of_injective _ e.injective]
    exact ga x hx
  have cov (y : α) (hy : y ∈ V) : ∃ J ∈ P, y ∈ J := by
    obtain ⟨e,rfl,mv,rel⟩ := t x (s.1 hx) y hy
    exact ⟨_,closed _ ⟨mv,rel⟩ S hS,mem_image_of_mem e hx⟩
  obtain ⟨kd,vd,inc⟩ := partition_count t (s.2.1.mono s.1)
    (fun J hj => (data J hj).1.1) (fun J hj => (data J hj).2.1)
    (fun J hj => (data J hj).2.2) di cov closed
  have bound : r ≤ (bd R V S).card + a := by
    have ho : out R V x ⊆ bd R V S ∪ out R S x := by
      intro y hy
      obtain ⟨yv,xy⟩ := mem_filter.mp hy
      by_cases ys : y ∈ S
      · exact mem_union_right _ (mem_filter.mpr ⟨ys,xy⟩)
      · exact mem_union_left _ (mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨yv,Or.inr ⟨x,hx,xy⟩⟩,ys⟩)
    rw [← (g x (s.1 hx)).1, ← (ga x hx).1]
    exact (card_le_card ho).trans (card_union_le _ _)
  refine ⟨⟨P, S.card, a, (bd R V S).card, card_pos.mpr s.2.1, le, kd, vd, bound,
    ?_, ?_, cov, inc, ?_, ?_⟩⟩
  · intro J hj
    obtain ⟨j,js,jb⟩ := data J hj
    exact ⟨j.1,js,vt J hj,reg J hj,jb⟩
  · intro J hj K hk ne
    exact disjoint_left.mpr fun {v} vj vk => ne (di J hj K hk ⟨v,mem_inter.mpr ⟨vj,vk⟩⟩)
  · exact fun T ts tn te => (l T ⟨ts,tn,te⟩).1
  · exact fun T ts tn te => (lr T ⟨ts,tn,te⟩).1

/-- Minimum positive or negative atoms and their incidence counts. -/
theorem getBlocks (size : 2 ≤ V.card) (o : Oriented R V) (t : VT R V) (g : Reg R V r) :
    Nonempty (Blocks R V r) ∨ Nonempty (Blocks (flip R) V r) := by
  let p : (α → α → Prop) × Finset α → Prop := fun q =>
    (q.1 = R ∨ q.1 = flip R) ∧ Valid q.1 V q.2
  have start : ∃ q, p q := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp size
    have v (D : α → α → Prop) (n : ¬ D x y) : Valid D V {x} := by
      refine ⟨singleton_subset_iff.mpr hx,singleton_nonempty x,?_⟩
      apply card_lt_card
      refine ⟨filter_subset _ _, fun sub => ?_⟩
      have h := (mem_filter.mp (sub hy)).2
      simp [Ne.symm hxy, n] at h
    by_cases xy : R x y
    · exact ⟨(flip R,{x}), Or.inr rfl, v _ (o x hx y hy xy)⟩
    · exact ⟨(R,{x}), Or.inl rfl, v _ xy⟩
  obtain ⟨⟨D,H⟩, ⟨choice,hH⟩, min_b, min_h⟩ := lexChoice p
      (fun q => (bd q.1 V q.2).card) (fun q => q.2.card) start
  have least (A : α → α → Prop) (hA : A = R ∨ A = flip R) :
      LeastCut A V H.card (bd D V H).card := by
    intro J j
    exact ⟨min_b (A,J) ⟨hA,j⟩, min_h (A,J) ⟨hA,j⟩⟩
  change D = R ∨ D = flip R at choice
  rcases choice with rfl | rfl
  · exact Or.inl (makeBlocks t g hH (least _ (Or.inl rfl)) (least _ (Or.inr rfl)))
  · exact Or.inr (makeBlocks t.rev g.rev hH (least _ (Or.inr rfl)) (least R (Or.inl rfl)))

#print axioms getBlocks

end CH
