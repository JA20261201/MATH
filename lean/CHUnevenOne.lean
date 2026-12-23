import CHUneven
import CHThreeBalance

/-!
# One smaller part and two parts of the threshold size

When both outgoing sides of the small part violate the incoming cap,
the other two parts share enough witnesses to exhaust the total slack.
A lower internal degree in the small part makes its raw outgoing count
larger and strengthens the contradiction.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Uneven

variable {α : Type*} [DecidableEq α] {X Y Z V : Finset α}
    {R : α → α → Prop} {d r : ℕ}

/-- The charge on a set of common witnesses covers the size difference.
If the internal degree is smaller, the raw count supplies the extra term. -/
private theorem enough_loss {n k a : ℕ} (large : 2*r < d) (near : d+r ≤ n+2)
    (small : 3*a < n) (le : a ≤ r) (count : d+1 ≤ k+r) :
    (d+r)*d < n*(d+(r-a)) + k*(d+1-2*r) := by
  have scale := Nat.mul_le_mul_right d near
  rw [Nat.add_mul n 2] at scale
  rw [Nat.mul_add n]
  have two := Nat.mul_le_mul_left k (show 2 ≤ d+1-2*r by omega)
  by_cases high : 2*r+3 ≤ d
  · have four := Nat.mul_le_mul_left k (show 4 ≤ d+1-2*r by omega)
    omega
  by_cases eq : a = r
  · have scale' := Nat.mul_le_mul_right d (show d+r ≤ n+1 by omega)
    rw [Nat.add_mul n 1, one_mul] at scale'
    omega
  have extra := Nat.mul_le_mul_left n (show 1 ≤ r-a by omega)
  rw [mul_one] at extra
  omega

variable (h : Uneven R X Y Z V d r)
include h

private theorem from_bad (bad : ¬ Safe R X Y d) :
    ∃ v ∈ X, d < (out (flip R) Y v).card ∧ d ≤ (out R Z v).card := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨v,hv,zero,big⟩ := bad
  have := h.row hv
  exact ⟨v,hv,big,by omega⟩

/-- An intersection in Z consists of vertices that can neither send many
arcs to Y nor receive many from Y. Count the savings on those rows. -/
private theorem double_bad (near : d+r ≤ X.card+2) (sy : Y.card = d+r)
    (sz : Z.card = d+r) (bad : ¬ Safe R X Y d) (bad' : ¬ Safe R X Z d)
    (ok : Safe R Z Y d) : False := by
  obtain ⟨v,hv,bv,av⟩ := h.from_bad bad
  obtain ⟨w,hw,bw,aw⟩ := h.rot.rot.swap.from_bad bad'
  let T := out R Z v ∩ out (flip R) Z w
  have sub : T ⊆ Z := inter_subset_left.trans (filter_subset _ _)
  have count : d+1 ≤ T.card+r := by
    have cap : (out R Z v ∪ out (flip R) Z w).card ≤ Z.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have := card_union_add_card_inter (out R Z v) (out (flip R) Z w)
    unfold T
    omega
  have large := h.large
  have loss (z : α) (hz : z ∈ Z) :
      (out (flip R) Y z).card + min (out R Y z).card d +
        (if z ∈ T then d+1-2*r else 0) ≤ d := by
    have cap := h.rot.swap.cap ok hz
    split
    · rename_i inside
      obtain ⟨vz,zw⟩ := mem_inter.mp inside
      have lo := avoid_arc h.rot.sub sy h.f (h.sub hv) (h.rot.rot.sub hz) (mem_filter.mp vz).2
      have hi := avoid_arc h.rot.sub sy h.f (h.rot.rot.sub hz) (h.sub hw) (mem_filter.mp zw).2
      omega
    · exact cap
  have total := sum_le_sum loss
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr sub, sum_const_nat (fun _ _ => rfl), sum_const_nat (fun _ _ => rfl)] at total
  have rev : clipped R Y Z d ≤ ∑ z ∈ Z, (out (flip R) Y z).card := by
    calc
      _ ≤ ∑ y ∈ Y, (out R Z y).card := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := double_count Y Z R
  change (∑ z ∈ Z, (out (flip R) Y z).card) + clipped R Z Y d +
    T.card*(d+1-2*r) ≤ Z.card*d at total
  obtain ⟨a,le,_,reg,_⟩ := h.lx
  have small : 3*a < X.card := by
    by_contra! no
    apply triangle_semidegree ⟨v,hv⟩ (h.o.sub h.sub) _ _ (h.f.sub h.sub)
    · intro x hx
      rwa [(reg x hx).1]
    · intro x hx
      rwa [(reg x hx).2]
  have out_sum : X.card * (d+(r-a)) ≤
      (∑ x ∈ X, (out R Y x).card) + ∑ x ∈ X, (out R Z x).card := by
    have eq : (∑ _ ∈ X, (d+(r-a))) = X.card * (d+(r-a)) :=
      sum_const_nat (fun _ _ => rfl)
    rw [← sum_add_distrib, ← eq]
    refine sum_le_sum fun x hx => ?_
    have := h.degree (h.sub hx)
    have := (reg x hx).1
    omega
  have left := h.swap.raw (h.reverse_safe bad)
  have right := h.rot.rot.raw (h.rot.rot.swap.reverse_safe bad')
  have rowY := h.rot.rows
  have rowZ := h.rot.rot.rows
  have excess := enough_loss large near small le count
  rw [sy] at left rowY
  rw [sz] at right rowZ total
  omega

private theorem big_pair (sy : Y.card = d+r) (sz : Z.card = d+r) :
    clipped R Y Z d + clipped R Z Y d ≤ Y.card*d := by
  by_cases side : Safe R Y Z d
  · exact h.rot.pair side
  have bound := h.rot.swap.pair (h.rot.reverse_safe side)
  rw [sz, ← sy, add_comm] at bound
  exact bound

/-- With just one violation all three pair inequalities are tight.
Every predecessor of its witness in Y must send nothing to Z. -/
private theorem single_bad (sx : X.card < d+r) (sy : Y.card = d+r)
    (sz : Z.card = d+r) (bad : ¬ Safe R X Y d) (ok : Safe R X Z d) : False := by
  obtain ⟨v,hv,bv,av⟩ := h.from_bad bad
  have large := h.large
  have yz := h.big_pair sy sz
  have yx := h.swap.pair (h.reverse_safe bad)
  have xz := h.rot.rot.swap.pair ok
  have rx := h.rows
  have ry := h.rot.rows
  have rz := h.rot.rot.rows
  have eq : Z.card*d = Y.card*d := by rw [sy, sz]
  have none : ∀ y ∈ out (flip R) Y v, (out R Z y).card = 0 := by
    intro y hy
    obtain ⟨hyY,yv⟩ := mem_filter.mp hy
    have hit : v ∈ out R X y := mem_filter.mpr ⟨hv,yv⟩
    exact h.pure sx (h.reverse_safe bad) (by omega) (by omega) (by omega) hyY
      (card_pos.mpr ⟨v,hit⟩)
  by_cases side : Safe R Y Z d
  · obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (out (flip R) Y v).card by omega)
    have zero := none y hy
    obtain ⟨hyY,yv⟩ := mem_filter.mp hy
    have cap := avoid_arc h.rot.rot.sub sz h.f (h.rot.sub hyY) (h.sub hv) yv
    have := h.rot.pair_eq side (by omega) hyY
    omega
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (out R Z v).card by omega)
    obtain ⟨hzZ,vz⟩ := mem_filter.mp hz
    have cap := avoid_arc h.rot.sub sy h.f (h.sub hv) (h.rot.rot.sub hzZ) vz
    have dis : Disjoint (out (flip R) Y v) (out (flip R) Y z) := by
      refine disjoint_left.mpr fun y hy hy' => ?_
      have hit : z ∈ out R Z y := mem_filter.mpr ⟨hzZ,(mem_filter.mp hy').2⟩
      exact (Nat.ne_of_gt (card_pos.mpr ⟨z,hit⟩)) (none y hy)
    have limit : (out (flip R) Y v ∪ out (flip R) Y z).card ≤ Y.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint dis, sy] at limit
    have := h.rot.swap.pair_eq (h.rot.reverse_safe side) (by omega) hzZ
    omega

/-- The two large parts have order d+r. The small part may have one or two
fewer vertices, and its regular degree may be correspondingly lower. -/
theorem one_small (sx : X.card < d+r) (near : d+r ≤ X.card+2)
    (sy : Y.card = d+r) (sz : Z.card = d+r) : False := by
  by_cases xy : Safe R X Y d
  · by_cases xz : Safe R X Z d
    · have := h.big_pair sy sz
      have := h.pair xy
      have := h.rot.rot.swap.pair xz
      have := h.rows
      have := h.rot.rows
      have := h.rot.rot.rows
      have := Nat.mul_lt_mul_of_pos_right (show X.card < Z.card by omega)
        (show 0 < d by have := h.large; omega)
      omega
    · exact h.rot.rot.swap.single_bad sx sz sy xz xy
  · by_cases xz : Safe R X Z d
    · exact h.single_bad sx sy sz xy xz
    · by_cases zy : Safe R Z Y d
      · exact h.double_bad near sy sz xy xz zy
      · exact h.rot.rot.swap.double_bad near sz sy xz xy (h.rot.swap.reverse_safe zy)

end CH.Uneven

#print axioms CH.Uneven.one_small
