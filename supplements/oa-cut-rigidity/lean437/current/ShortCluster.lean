import LongJoinBound

/-! Actual short centers of off-code cells and the marker separation
forced by a directed two-edge walk on a balanced cut. -/
namespace OAGeneralCuts
open Finset
universe u
variable {k : ℕ} {A : Type u}
local notation "P" => Fin (2*k)
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

@[simp] theorem mem_diffSites {x y : Word k A} {i : P} :
    i ∈ diffSites x y ↔ x i ≠ y i  := by
  classical
  simp [diffSites]

theorem diffSites_symm (x y : Word k A) : diffSites x y = diffSites y x := by
  ext i; simp [ne_comm]

theorem diffSites_triangle (x y z : Word k A) :
    (diffSites x z).card ≤ (diffSites x y).card + (diffSites y z).card := by
  have hsub : diffSites x z ⊆ diffSites x y ∪ diffSites y z := by
    intro i h
    simp only [mem_union,mem_diffSites] at *
    by_contra! h'
    exact h (h'.1.trans h'.2)
  exact (card_le_card hsub).trans (card_union_le _ _)

theorem code_dist_gt {T : Word k A → Prop} (D : ProjectionInjective T)
    {u v : Word k A} (hu : T u) (hv : T v) (hne : u ≠ v) :
    k < (diffSites u v).card := by
  classical
  by_contra! hc
  let G := (diffSites u v)ᶜ
  have hg : k ≤ G.card := by dsimp [G]; rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨I,hIG,hI⟩ := exists_subset_card_eq hg
  apply hne
  apply D hu hv I hI
  intro i hi
  have hn := mem_compl.mp (hIG hi)
  simpa only [mem_diffSites,not_not] using hn

def IsShortCenter (T : Word k A → Prop) (x w : Word k A) : Prop :=
  T w ∧ (diffSites x w).card ≤ k/2

theorem unique_short_center {T : Word k A → Prop} (D : ProjectionInjective T)
    {x u v : Word k A} (hu : IsShortCenter T x u) (hv : IsShortCenter T x v) :
    u = v := by
  by_contra hne
  have ht := diffSites_triangle u x v
  rw [diffSites_symm u x] at ht
  have hh := code_dist_gt D hu.1 hv.1 hne
  obtain ⟨_,hu⟩ := hu
  obtain ⟨_,hv⟩ := hv
  omega

def chosenShortCenter (T : Word k A → Prop) (x : Word k A) : Word k A :=
  if h : ∃ w, IsShortCenter T x w then Classical.choose h else x

theorem chosenShortCenter_eq {T : Word k A → Prop} (D : ProjectionInjective T)
    {x w : Word k A} (h : IsShortCenter T x w) :
    chosenShortCenter T x = w := by
  have hx : ∃ w, IsShortCenter T x w := ⟨w,h⟩
  rw [chosenShortCenter,dite_eq_left hx]
  exact unique_short_center D (Classical.choose_spec hx) h

def shortMarker (T : Word k A → Prop) (x : Word k A) : Option P :=
  if h : ∃ i, x i ≠ chosenShortCenter T x i then some (Classical.choose h) else none

theorem shortMarker_exists {T : Word k A → Prop} (D : ProjectionInjective T)
    {x w : Word k A} (hx : ¬ T x) (hw : IsShortCenter T x w) :
    ∃ i : P, shortMarker T x = some i ∧ x i ≠ w i := by
  have hc := chosenShortCenter_eq D hw
  have he : ∃ i, x i ≠ chosenShortCenter T x i := by
    rw [hc]
    by_contra! hn
    exact hx ((funext hn : x = w).symm ▸ hw.1)
  refine ⟨Classical.choose he,?_⟩
  constructor
  · rw [shortMarker,dite_eq_left he]
  · simpa only [hc] using Classical.choose_spec he

theorem diffSites_pos {x y : Word k A} (hne : x ≠ y) :
    0 < (diffSites x y).card := by
  apply card_pos.mpr
  by_contra! h
  exact hne (funext fun i => by
    by_contra hn
    have hh : i ∈ diffSites x y := mem_diffSites.mpr hn
    simp [h] at hh)

/-- Actual adjacent mixed residuals differ from their common codeword only
on opposite halves. Their Hamming distances to the center add exactly. -/
theorem path_short_center {T : Word k A → Prop} (D : ProjectionInjective T)
    {I : Finset P} (hI : I.card = k) {x y : Word k A}
    (hpath : Path T I x y) (hshort : (diffSites x y).card < k/2+2) :
    ∃ w, IsShortCenter T x w ∧ IsShortCenter T y w ∧
      diffSites x w ⊆ I ∧ diffSites y w ⊆ Iᶜ := by
  classical
  obtain ⟨u,v,z,hu,hv,hz,huv,hvz,rfl,rfl⟩ := hpath
  let x := mix I true u v
  let y := mix I true v z
  have hx : diffSites x v ⊆ I := by
    intro i hi
    by_contra hn
    exact (mem_diffSites.mp hi) (by simp [x,mix,hn])
  have hy : diffSites y v ⊆ Iᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro hn
    exact (mem_diffSites.mp hi) (by simp [y,mix,hn])
  have he : diffSites x y = diffSites x v ∪ diffSites y v := by
    ext i
    simp only [mem_diffSites,mem_union]
    by_cases hi : i ∈ I <;> simp [x,y,mix,hi,ne_comm]
  have hdis : Disjoint (diffSites x v) (diffSites y v) := by
    rw [disjoint_left]
    intro i hxi hyi
    exact (mem_compl.mp (hy hyi)) (hx hxi)
  have hsum : (diffSites x y).card = (diffSites x v).card + (diffSites y v).card := by
    rw [he,card_union_of_disjoint hdis]
  have hx0 : 0 < (diffSites x v).card := diffSites_pos (fun e =>
    edge_off D hI hu hv huv (show T x from by rw [e]; exact hv))
  have hy0 : 0 < (diffSites y v).card := diffSites_pos (fun e =>
    edge_off D hI hv hz hvz (show T y from by rw [e]; exact hv))
  change (diffSites x y).card < k/2+2 at hshort
  change ∃ w, IsShortCenter T x w ∧ IsShortCenter T y w ∧ diffSites x w ⊆ I ∧ diffSites y w ⊆ Iᶜ
  refine ⟨v,⟨hv,?_⟩,⟨hv,?_⟩,hx,hy⟩ <;> omega

/-- The short walk forces both cells to have the same unique chosen center,
and their respective marker coordinates land on opposite sides of the cut. -/
theorem short_path_marker_bridge {T : Word k A → Prop} (D : ProjectionInjective T)
    {I : Finset P} (hI : I.card = k) {x y : Word k A}
    (hpath : Path T I x y) (hshort : (diffSites x y).card < k/2+2) :
    chosenShortCenter T x = chosenShortCenter T y ∧
      ∃ i j : P, shortMarker T x = some i ∧ shortMarker T y = some j ∧
        i ∈ I ∧ j ∉ I := by
  obtain ⟨w,hx,hy,hxI,hyI⟩ := path_short_center D hI hpath hshort
  obtain ⟨hox,hoy⟩ := path_off D hI hpath
  obtain ⟨i,hi,hine⟩ := shortMarker_exists D hox hx
  obtain ⟨j,hj,hjne⟩ := shortMarker_exists D hoy hy
  exact ⟨(chosenShortCenter_eq D hx).trans (chosenShortCenter_eq D hy).symm,
    i,j,hi,hj,hxI (mem_diffSites.mpr hine),mem_compl.mp (hyI (mem_diffSites.mpr hjne))⟩

/-- A marker for a given center is a real chosen mismatch of an off-support
residual word with that center, not an arbitrary abstract tag. -/
def centerMarkers (T : Word k A → Prop) (F : Finset (Word k A)) (w : Word k A) :
    Finset P :=
  univ.filter fun i => ∃ x ∈ F, chosenShortCenter T x = w ∧ shortMarker T x = some i

def splitCenter (T : Word k A → Prop) (F : Finset (Word k A)) (I : Finset P)
    (w : Word k A) : Prop :=
  ∃ i j, i ∈ centerMarkers T F w ∧ j ∈ centerMarkers T F w ∧ i ∈ I ∧ j ∉ I

/-- If a cut contains no joins of long pairs, any actual two-edge path
involves a split center. Thus removing all residual cells of split centers
eliminates all two-edge paths, including repeated endpoints. -/
theorem walk_forces_split_center {T : Word k A → Prop} (D : ProjectionInjective T)
    {F : Finset (Word k A)} {I : Finset P} (hI : I.card = k)
    (hlong : ∀ x y, x ∈ F → y ∈ F → k/2+2 ≤ (diffSites x y).card → ¬T (mix I true x y))
    {x y : Word k A} (hx : x ∈ F) (hy : y ∈ F) (hpath : Path T I x y) :
    chosenShortCenter T x = chosenShortCenter T y ∧
      splitCenter T F I (chosenShortCenter T x) := by
  classical
  have hjoin : T (mix I true y x) := by
    obtain ⟨u,v,z,hu,hv,hz,huv,hvz,rfl,rfl⟩ := hpath
    have he : mix I true (mix I true v z) (mix I true u v) = v := by
      funext i
      by_cases hi : i ∈ I <;> simp [mix,hi]
    exact he.symm ▸ hv
  have hshort : (diffSites x y).card < k/2+2 := by
    by_contra! hn
    rw [diffSites_symm x y] at hn
    exact hlong y x hy hx hn hjoin
  obtain ⟨hc,i,j,hi,hj,hiI,hjI⟩ := short_path_marker_bridge D hI hpath hshort
  exact ⟨hc,i,j,mem_filter.mpr ⟨mem_univ _,x,hx,rfl,hi⟩,
    mem_filter.mpr ⟨mem_univ _,y,hy,hc.symm,hj⟩,hiI,hjI⟩

theorem centerPruned_no_path {T : Word k A → Prop} (D : ProjectionInjective T)
    {F : Finset (Word k A)} {I : Finset P} (hI : I.card = k)
    (hlong : ∀ x y, x ∈ F → y ∈ F → k/2+2 ≤ (diffSites x y).card → ¬T (mix I true x y))
    {x y : Word k A} (hx : x ∈ F) (hy : y ∈ F)
    (hkeep : ¬ splitCenter T F I (chosenShortCenter T x)) : ¬ Path T I x y :=
  fun h => hkeep (walk_forces_split_center D hI hlong hx hy h).2

/-- Every actual marker comes from a residual cell of that cluster;
different marker coordinates cannot use the same selected cell. -/
theorem centerMarkers_card_le (T : Word k A → Prop) (F : Finset (Word k A))
    (w : Word k A) :
    (centerMarkers T F w).card ≤ (F.filter (fun x => chosenShortCenter T x=w)).card := by
  classical
  let f := fun i : P =>
    if h : ∃ x ∈ F, chosenShortCenter T x = w ∧ shortMarker T x = some i then
      Classical.choose h else w
  have hf (i : P) (hi : i ∈ centerMarkers T F w) :
      f i ∈ F ∧ chosenShortCenter T (f i) = w ∧ shortMarker T (f i) = some i := by
    have h := (mem_filter.mp hi).2
    simpa only [f,dite_eq_left h] using Classical.choose_spec h
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨h1,h2,h3⟩ := hf i hi
    exact mem_filter.mpr ⟨h1,h2⟩
  · intro i hi j hj e
    have h1 := (hf i hi).2.2
    have h2 := (hf j hj).2.2
    rw [e] at h1
    exact Option.some.inj (h1.symm.trans h2)

theorem center_partition_card (T : Word k A → Prop) (F : Finset (Word k A)) :
    F.card = ∑ w ∈ F.image (chosenShortCenter T),
        (F.filter (fun x => chosenShortCenter T x = w)).card := by
  classical
  exact card_eq_sum_card_image _ _

end
end OAGeneralCuts

#print axioms OAGeneralCuts.unique_short_center
#print axioms OAGeneralCuts.path_short_center
#print axioms OAGeneralCuts.short_path_marker_bridge
#print axioms OAGeneralCuts.walk_forces_split_center
#print axioms OAGeneralCuts.centerPruned_no_path

#print axioms OAGeneralCuts.centerMarkers_card_le
#print axioms OAGeneralCuts.center_partition_card
