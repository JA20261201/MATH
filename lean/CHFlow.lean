import CHParts
import CHThree
import CHRoute

/-!
# A single designated destination per part

The hypothesis is local. Arcs outside the designated pairs may exist.
Each vertex must still meet the global threshold after those arcs are omitted.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]
variable {R : α → α → Prop} {V U : Finset α} {I : Finset ι}
    {P : ι → Finset α} {f : ι → ι}

private theorem count_out {W Z : Finset α} {v : α}
    (d : V.card ≤ 3 * (out R (W ∪ Z) v).card)
    (h : 3 * (out R W v).card < W.card) : V.card < W.card + 3*Z.card := by
  unfold out at *
  rw [filter_union] at d
  have := card_union_le (W.filter (fun w => R v w)) (Z.filter (fun w => R v w))
  have := card_filter_le Z (fun w => R v w)
  omega

omit [DecidableEq α] in
private theorem transfer {Q : α → α → Prop} {W : Finset α} {v : α}
    (lv : U ⊆ V) (h : W ⊆ U) (e : ∀ w ∈ W, R v w → Q v w)
    (d : V.card ≤ 3 * (out R W v).card) :
    U.card ≤ 3 * (out Q U v).card := by
  have ss : out R W v ⊆ out Q U v := fun _ hw =>
    mem_filter.mpr ⟨h (mem_filter.mp hw).1,e _ (mem_filter.mp hw).1 (mem_filter.mp hw).2⟩
  have := card_le_card lv
  have := card_le_card ss
  omega

omit [DecidableEq α] in
private theorem vt_congr {Q : α → α → Prop} (t : VT R V)
    (e : ∀ x ∈ V, ∀ y ∈ V, Q x y ↔ R x y) : VT Q V := by
  intro x hx y hy
  obtain ⟨a,eq,mem,edge⟩ := t x hx y hy
  refine ⟨a,eq,mem,?_⟩
  intro v hv w hw
  rw [e v hv w hw,e _ ((mem v).mpr hv) _ ((mem w).mpr hw),edge v hv w hw]

private theorem three_restrict {X Y Z : Finset α}
    (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (xy : Disjoint X Y) (yz : Disjoint Y Z) (zx : Disjoint Z X)
    (o : Oriented R V) (free : Free R V) (sub : X ∪ Y ∪ Z ⊆ V)
    (tx : VT R X) (ty : VT R Y) (tz : VT R Z)
    (dx : ∀ x ∈ X, V.card ≤ 3 * (out R (X ∪ Y) x).card)
    (dy : ∀ y ∈ Y, V.card ≤ 3 * (out R (Y ∪ Z) y).card)
    (dz : ∀ z ∈ Z, V.card ≤ 3 * (out R (Z ∪ X) z).card) : False := by
  let Q := fun v w => R v w ∧ ((v ∈ X ∧ w ∈ X ∪ Y) ∨ (v ∈ Y ∧ w ∈ Y ∪ Z) ∨
    (v ∈ Z ∧ w ∈ Z ∪ X))
  have oq : Oriented Q (X ∪ Y ∪ Z) :=
    fun i hi j hj h l => o _ (sub hi) _ (sub hj) h.1 l.1
  have fq : Free Q (X ∪ Y ∪ Z) :=
    fun i hi j hj k hk h l m => free _ (sub hi) _ (sub hj) _ (sub hk) h.1 l.1 m.1
  have dq : MinThird Q (X ∪ Y ∪ Z) := by
    intro v hv
    simp only [mem_union] at hv
    rcases hv with (a|b)|c
    · exact transfer sub subset_union_left
        (fun _ hm e => ⟨e,.inl ⟨a,hm⟩⟩) (dx v a)
    · exact transfer sub (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
        (fun _ hm e => ⟨e,.inr (.inl ⟨b,hm⟩)⟩) (dy v b)
    · exact transfer sub (union_subset subset_union_right (subset_union_left.trans subset_union_left))
        (fun _ hm e => ⟨e,.inr (.inr ⟨c,hm⟩)⟩) (dz v c)
  have qx : VT Q X := vt_congr tx fun _ a _ b =>
    ⟨fun e => e.1,fun e => ⟨e,.inl ⟨a,mem_union_left _ b⟩⟩⟩
  have qy : VT Q Y := vt_congr ty fun _ a _ b =>
    ⟨fun e => e.1,fun e => ⟨e,.inr (.inl ⟨a,mem_union_left _ b⟩)⟩⟩
  have qz : VT Q Z := vt_congr tz fun _ a _ b =>
    ⟨fun e => e.1,fun e => ⟨e,.inr (.inr ⟨a,mem_union_left _ b⟩)⟩⟩
  refine triangle_three_cycle hx hy hz xy yz zx oq dq qx qy qz ?_ ?_ ?_ fq
  · intro y yY x xX e
    rcases e.2 with a|b|c
    · exact disjoint_left.mp xy a.1 yY
    · exact (mem_union.mp b.2).elim (disjoint_left.mp xy xX) (disjoint_left.mp zx.symm xX)
    · exact disjoint_left.mp yz yY c.1
  · intro z zZ y yY e
    rcases e.2 with a|b|c
    · exact disjoint_left.mp zx zZ a.1
    · exact disjoint_left.mp yz b.1 zZ
    · exact (mem_union.mp c.2).elim (disjoint_left.mp yz yY) (disjoint_left.mp xy.symm yY)
  · intro x xX z zZ e
    rcases e.2 with a|b|c
    · exact (mem_union.mp a.2).elim (disjoint_left.mp zx zZ) (disjoint_left.mp yz.symm zZ)
    · exact disjoint_left.mp xy xX b.1
    · exact disjoint_left.mp zx c.1 xX

/-- A finite partition into transitive parts, with one designated other
part per source. The designated pair for a source must provide the global
outdegree threshold at every vertex of that source. -/
theorem triangle_of_destinations (ne : I.Nonempty) (pieces : ∀ i ∈ I, (P i).Nonempty)
    (cover : I.biUnion P = V) (pair : (I : Set ι).PairwiseDisjoint P)
    (o : Oriented R V) (vt : ∀ i ∈ I, VT R (P i))
    (maps : ∀ i ∈ I, f i ∈ I) (moves : ∀ i ∈ I, f i ≠ i)
    (degrees : ∀ i ∈ I, ∀ v ∈ P i, V.card ≤ 3 * (out R (P i ∪ P (f i)) v).card) :
    ¬ Free R V := by
  intro free
  have inside : ∀ i ∈ I, P i ⊆ V := biUnion_subset.mp cover.subset
  have bound (i : ι) (hi : i ∈ I) :
      (∑ j ∈ I, (P j).card) < (P i).card + 3*(P (f i)).card := by
    rw [← card_biUnion pair,cover]
    obtain ⟨v,hv⟩ := pieces i hi
    obtain ⟨r,reg⟩ := (vt i hi).reg
    have hit := vt_bound (pieces i hi) (o.sub (inside i hi)) (free.sub (inside i hi))
      (vt i hi) reg
    exact count_out (degrees i hi v hv) (by rw [(reg v hv).1]; exact hit)
  rcases short_route I f (fun i => (P i).card) ne maps moves
    (fun i hi => card_pos.mpr (pieces i hi)) bound with ⟨i,hi,h2⟩|⟨i,hi,h3⟩
  · have hj := maps i hi
    have sub := union_subset (inside i hi) (inside _ hj)
    have minD : MinThird R (P i ∪ P (f i)) := by
      intro v hv
      rcases mem_union.mp hv with a|b
      · exact transfer sub (Subset.refl _) (fun _ _ => id) (degrees i hi v a)
      · have dv := degrees _ hj v b
        rw [h2, union_comm] at dv
        exact transfer sub (Subset.refl _) (fun _ _ => id) dv
    exact triangle_two_parts (pieces i hi) (pieces _ hj) (pair hi hj (moves i hi).symm)
      (o.sub sub) minD (vt i hi) (vt _ hj) (free.sub sub)
  · have hj := maps i hi
    have hk := maps _ hj
    have sub := union_subset (union_subset (inside i hi) (inside _ hj)) (inside _ hk)
    have diff : f (f i) ≠ i := by
      intro h
      exact moves i hi ((congrArg f h).symm.trans h3)
    have dz := degrees _ hk
    rw [h3] at dz
    exact three_restrict (pieces i hi) (pieces _ hj) (pieces _ hk)
      (pair hi hj (moves i hi).symm) (pair hj hk (moves _ hj).symm)
      (pair hk hi diff) o free sub (vt i hi) (vt _ hj) (vt _ hk)
      (degrees i hi) (degrees _ hj) dz

end CH

#print axioms CH.triangle_of_destinations
