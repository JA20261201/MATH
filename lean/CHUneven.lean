import CHPrime
import CHPair
import CHClash

/-!
# Rounded thresholds for three unequal parts

Here d+r is the global outdegree threshold. A part of order m can have
internal degree anywhere from m-d to r. The same truncation at d applies
to every ordered pair, even when sizes and internal degrees both vary.
-/
namespace CH
open Finset
open scoped Classical
noncomputable section
variable {α : Type*} [DecidableEq α] {X Y Z V : Finset α} {R : α → α → Prop} {d r : ℕ}
/-- At a smaller order, use only the boundary needed by the cap.
When the full degree r occurs, equality also needs a strict cap on mixed rows. -/
def Needed (m d r a : ℕ) : ℕ :=
  if a = r then min a (m - d + 1) else m - d

def Layer (R : α → α → Prop) (X : Finset α) (d r : ℕ) : Prop :=
  ∃ a, a ≤ r ∧ X.card ≤ d+a ∧ Reg R X a ∧ Expands R X (Needed X.card d r a)
structure Uneven (R : α → α → Prop) (X Y Z V : Finset α) (d r : ℕ) : Prop where
  cover : X ∪ Y ∪ Z = V
  o : Oriented R V
  f : Free R V
  deg : ∀ v ∈ V, d+r ≤ (out R V v).card
  large : 2*r < d
  lx : Layer R X d r
  ly : Layer R Y d r
  lz : Layer R Z d r

namespace Uneven
variable (h : Uneven R X Y Z V d r)
include h

theorem rot : Uneven R Y Z X V d r :=
  ⟨by rw [union_comm _ X, ← union_assoc, h.cover], h.o, h.f, h.deg, h.large, h.ly,h.lz,h.lx⟩

theorem swap : Uneven R Y X Z V d r :=
  ⟨by rw [union_comm Y X,h.cover], h.o, h.f, h.deg, h.large, h.ly,h.lx,h.lz⟩

theorem sub : X ⊆ V := (subset_union_left.trans subset_union_left).trans h.cover.subset

theorem sx : X.card ≤ d+r := by
  obtain ⟨_,a,b,_⟩ := h.lx
  omega

theorem degree {v : α} (hv : v ∈ V) :
    d+r ≤ (out R X v).card + (out R Y v).card + (out R Z v).card := by
  have a := h.deg v hv
  have eq : out R V v = out R X v ∪ out R Y v ∪ out R Z v := by
    unfold out
    rw [← h.cover, filter_union, filter_union]
  rw [eq] at a
  have := card_union_le (out R X v) (out R Y v)
  have := card_union_le (out R X v ∪ out R Y v) (out R Z v)
  omega

theorem row {v : α} (hv : v ∈ X) :
    d ≤ min (out R Y v).card d + min (out R Z v).card d := by
  obtain ⟨_,a,_,reg,_⟩ := h.lx
  have := h.degree (h.sub hv)
  have := (reg v hv).1
  omega

theorem rows : X.card*d ≤ clipped R X Y d + clipped R X Z d := by
  have s := sum_le_sum (fun x hx => h.row (v := x) hx)
  rw [sum_const_nat (fun _ _ => rfl), sum_add_distrib] at s
  exact s

theorem reverse_safe (bad : ¬ Safe R X Y d) : Safe R Y X d := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨v,hv,bv,cv⟩ := bad
  intro w hw bw
  by_contra! cw
  have sz := h.rot.rot.sx
  have sum := card_union_add_card_inter (out R Z v) (out R Z w)
  have cap : (out R Z v ∪ out R Z w).card ≤ Z.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hr := h.large
  have := h.row hv
  have := h.swap.row hw
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (out R Z v ∩ out R Z w).card by omega)
  obtain ⟨vz,wz⟩ := mem_inter.mp hz
  obtain ⟨hzZ,e⟩ := mem_filter.mp vz
  have zv := h.rot.rot.sub hzZ
  have := avoid_arc h.rot.sub rfl h.f (h.sub hv) zv e
  have := avoid_arc h.sub rfl h.f (h.rot.sub hw) zv (mem_filter.mp wz).2
  have := h.rot.rot.row hzZ
  have := h.sx
  have := h.rot.sx
  omega

theorem cap (ok : Safe R X Y d) {x : α} (hx : x ∈ X) :
    (out (flip R) Y x).card + min (out R Y x).card d ≤ d := by
  by_cases e : (out R Y x).card = 0
  · have := ok x hx e
    omega
  obtain ⟨a,_,b,_,ex⟩ := h.ly
  have := incoming_expand h.rot.sub h.o h.f ex (h.sub hx) (Nat.pos_of_ne_zero e)
  unfold Needed at this
  split at this <;> omega

theorem raw (ok : Safe R X Y d) :
    clipped R X Y d + (∑ y ∈ Y, (out R X y).card) ≤ X.card*d := by
  have sum := sum_le_sum (fun x hx => h.cap ok (x := x) hx)
  rw [sum_add_distrib, sum_const_nat (fun _ _ => rfl), Nat.add_comm] at sum
  have rev : (∑ y ∈ Y, (out R X y).card) = ∑ x ∈ X, (out (flip R) Y x).card :=
    double_count Y X R
  rwa [rev]

theorem pair (ok : Safe R X Y d) :
    clipped R X Y d + clipped R Y X d ≤ X.card*d :=
  (Nat.add_le_add_left (sum_le_sum fun _ _ => min_le_left _ _) _).trans (h.raw ok)

theorem pair_eq (ok : Safe R X Y d)
    (eq : X.card*d ≤ clipped R X Y d + clipped R Y X d) {x : α} (hx : x ∈ X) :
    (out (flip R) Y x).card + min (out R Y x).card d = d := by
  have low : clipped R Y X d ≤ ∑ x ∈ X, (out (flip R) Y x).card := by
    calc
      _ ≤ ∑ y ∈ Y, (out R X y).card := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := double_count Y X R
  by_contra ne
  have s := sum_lt_sum (fun v hv => h.cap ok (x := v) hv)
    ⟨x,hx,lt_of_le_of_ne (h.cap ok hx) ne⟩
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl)] at s
  unfold clipped at eq low
  omega

theorem row_eq (eq : clipped R X Y d + clipped R X Z d ≤ X.card*d) {x : α} (hx : x ∈ X) :
    min (out R Y x).card d + min (out R Z x).card d = d := by
  by_contra ne
  have s := sum_lt_sum (fun v hv => h.row (v := v) hv)
    ⟨x,hx,lt_of_le_of_ne (h.row hx) (Ne.symm ne)⟩
  rw [sum_const_nat (fun _ _ => rfl),sum_add_distrib] at s
  exact (not_lt_of_ge eq) s

/-- When X is smaller than the threshold, equality in these three sums
forces every vertex of Y sending to X to send nothing to Z. -/
theorem pure (small : X.card < d+r) (ok : Safe R Y X d)
    (eq : Y.card*d ≤ clipped R Y X d + clipped R X Y d)
    (rowx : clipped R X Y d + clipped R X Z d ≤ X.card*d)
    (rowy : clipped R Y X d + clipped R Y Z d ≤ Y.card*d)
    {y : α} (hy : y ∈ Y) (pos : 0 < (out R X y).card) : (out R Z y).card = 0 := by
  have pairy := h.swap.pair_eq ok eq hy
  have sumy := h.swap.row_eq rowy hy
  have hr := h.large
  suffices zero : (out (flip R) X y).card = 0 by omega
  by_contra nz
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
  obtain ⟨hxX,e⟩ := mem_filter.mp hx
  have bpos := card_pos.mpr (show (out R Y x).Nonempty from
    ⟨y,mem_filter.mpr ⟨hy,e⟩⟩)
  have bcap : (out R Y x).card ≤ d := by
    by_contra! excess
    have lt : clipped R X Y d < ∑ t ∈ X, (out R Y t).card :=
      sum_lt_sum (fun _ _ => min_le_left _ _)
        ⟨x,hxX,lt_of_le_of_lt (min_le_right _ _) excess⟩
    have := h.swap.raw ok
    omega
  obtain ⟨a,le,_,reg,ex⟩ := h.lx
  have high := h.degree (h.sub hxX)
  have own := (reg x hxX).1
  have sx := h.row_eq rowx hxX
  have same : a = r := by omega
  have := incoming_expand h.sub h.o h.f ex (h.swap.sub hy) pos
  rw [Needed, ite_eq_left same] at this
  omega

end Uneven
end
end CH

#print axioms CH.Uneven.reverse_safe
#print axioms CH.Uneven.pair
#print axioms CH.Uneven.row_eq
#print axioms CH.Uneven.pair_eq
#print axioms CH.Uneven.pure
