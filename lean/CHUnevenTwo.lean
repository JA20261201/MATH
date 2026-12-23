import CHUneven

/-!
# Two smaller parts

The part sizes are q-1, q-1 and q. The common allowance used to count
arcs is d=q-r. If both smaller parts violate the cap towards the larger
one, each shared predecessor costs at least two units of the allowance.
One violation forces equality in the counts, which also leads to a
forbidden configuration.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Uneven

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {d r : ℕ} (h : Uneven R X Y Z V d r)
include h

private lemma pair_small (eq : X.card = Y.card) :
    clipped R X Y d + clipped R Y X d ≤ X.card*d := by
  by_cases ok : Safe R X Y d
  · exact h.pair ok
  rw [eq, add_comm]
  exact h.swap.pair (h.reverse_safe ok)

/-- Shared predecessors in Z have fewer than r incoming arcs from
each small part, giving a loss of more than d over all these vertices. -/
private lemma both_loss (sx : X.card + 1 = d+r) (sy : Y.card + 1 = d+r)
    (sz : Z.card = d+r) (bad : ¬ Safe R X Z d) (bad' : ¬ Safe R Y Z d) :
    clipped R X Z d + clipped R Y Z d + d < Z.card * d := by
  have zx := h.rot.rot.swap.reverse_safe bad
  have zy := h.rot.reverse_safe bad'
  unfold Safe at bad bad'
  push Not at bad bad'
  obtain ⟨v,vx,zero,cv⟩ := bad
  obtain ⟨w,wy,zero',cw⟩ := bad'
  have hr := h.large
  have av := h.row vx
  have aw := h.rot.row wy
  let K := out (flip R) Z v ∩ out (flip R) Z w
  have sub : K ⊆ Z := inter_subset_left.trans (filter_subset _ _)
  have hi : (out (flip R) Z v ∪ out (flip R) Z w).card ≤ Z.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have big : d < K.card * 2 := by
    have := card_union_add_card_inter (out (flip R) Z v) (out (flip R) Z w)
    unfold K
    omega
  have loss (z : α) (hz : z ∈ Z) :
      (out (flip R) X z).card + (out (flip R) Y z).card +
        (if z ∈ K then 2 else 0) ≤ d := by
    split
    · next hit =>
      obtain ⟨zv,zw⟩ := mem_inter.mp hit
      have a := avoid_arc h.sub rfl h.f (h.rot.rot.sub hz) (h.rot.sub wy) (mem_filter.mp zw).2
      have b := avoid_arc h.rot.sub rfl h.f (h.rot.rot.sub hz) (h.sub vx) (mem_filter.mp zv).2
      omega
    · have a := h.rot.rot.cap zx hz
      have b := h.rot.swap.cap zy hz
      have c := h.rot.rot.row hz
      omega
  have eq : Z.filter (· ∈ K) = K := by
    ext z
    exact mem_filter.trans ⟨fun a => a.2, fun h => ⟨sub h,h⟩⟩
  have t := sum_le_sum loss
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, eq, sum_const_nat (fun _ _ => rfl),
    sum_const_nat (fun _ _ => rfl)] at t
  have lower (U : Finset α) :
      clipped R U Z d ≤ ∑ z ∈ Z, (out (flip R) U z).card := by
    calc
      _ ≤ ∑ u ∈ U, (out R Z u).card := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := double_count U Z R
  have a := lower X
  have b := lower Y
  omega

/-- If the in-neighbors in Z of a witness v send nothing to Y, then
an out-neighbor of v in Y misses too many vertices of Z. -/
private lemma miss_large (sz : Z.card = d+r) {v : α} (vx : v ∈ X)
    (cv : d < (out (flip R) Z v).card) (av : d ≤ (out R Y v).card)
    (full : ∀ y ∈ Y, (out (flip R) Z y).card + min (out R Z y).card d = d)
    (miss : ∀ z ∈ Z, R z v → (out R Y z).card = 0) : False := by
  have hr := h.large
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (out R Y v).card by omega)
  obtain ⟨hy,vy⟩ := mem_filter.mp hy
  have di : Disjoint (out (flip R) Z y) (out R Z y) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨hz,zy⟩ := mem_filter.mp hz
    exact h.o z (h.rot.rot.sub hz) y (h.rot.sub hy) zy (mem_filter.mp hz').2
  have avoid : Disjoint (out (flip R) Z y ∪ out R Z y) (out (flip R) Z v) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨hzZ,zv⟩ := mem_filter.mp hz'
    rcases mem_union.mp hz with a | b
    · have p : 0 < (out R Y z).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,(mem_filter.mp a).2⟩⟩
      exact (miss z hzZ zv).not_gt p
    · exact h.f v (h.sub vx) y (h.rot.sub hy) z (h.rot.rot.sub hzZ) vy (mem_filter.mp b).2 zv
  have bound : (out (flip R) Z y ∪ out R Z y ∪ out (flip R) Z v).card ≤ Z.card :=
    card_le_card (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
      (filter_subset _ _))
  rw [card_union_of_disjoint avoid,card_union_of_disjoint di] at bound
  have := full y hy
  omega

private lemma one_bad (sx : X.card + 1 = d+r) (sy : Y.card + 1 = d+r)
    (sz : Z.card = d+r) (bad : ¬ Safe R X Z d) (ok : Safe R Y Z d) : False := by
  have k := h.rot.rot.swap
  have zx := k.reverse_safe bad
  have xy := h.pair_small (by omega)
  have xz := h.rot.rot.pair zx
  have yz := h.rot.pair ok
  have a := h.rows
  have b := h.rot.rows
  have c := h.rot.rot.rows
  have full (y : α) (hy : y ∈ Y) :
      (out (flip R) Z y).card + min (out R Z y).card d = d :=
    h.rot.pair_eq ok (by omega) hy
  unfold Safe at bad
  push Not at bad
  obtain ⟨v,vx,zero,cv⟩ := bad
  have rowv := h.row vx
  refine h.miss_large sz vx cv (by omega) full ?_
  intro z hz zv
  exact k.pure (by omega) zx (by omega) (by omega) (by omega) hz
    (card_pos.mpr ⟨v,mem_filter.mpr ⟨vx,zv⟩⟩)

/-- A putative triangle-free configuration with two parts of size q-1
and one of size q is impossible. -/
theorem two_small (sx : X.card + 1 = d+r) (sy : Y.card + 1 = d+r)
    (sz : Z.card = d+r) : False := by
  have xy := h.pair_small (by omega)
  have a := h.rows
  have b := h.rot.rows
  have c := h.rot.rot.rows
  have diff : Z.card*d = X.card*d+d := by rw [sz, ← sx, Nat.add_mul, Nat.one_mul]
  have hr := h.large
  by_cases ok : Safe R X Z d
  · by_cases ok' : Safe R Y Z d
    · have xz := h.rot.rot.swap.pair ok
      have yz := h.rot.pair ok'
      omega
    exact h.swap.one_bad sy sx sz ok' ok
  by_cases ok' : Safe R Y Z d
  · exact h.one_bad sx sy sz ok ok'
  have loss := h.both_loss sx sy sz ok ok'
  have equal : Y.card*d = X.card*d := congrArg (· * d) (by omega)
  omega

end CH.Uneven

#print axioms CH.Uneven.two_small
