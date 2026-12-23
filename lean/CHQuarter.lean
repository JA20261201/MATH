import CHStrict
import CHClash
import CHThreeBalance

/-!
# Three expanding parts with arbitrary edges between them

Internal indegrees and outdegrees are r, and each part has m vertices.
For 4r ≤ m+2, a violation of the incoming cap on even one side of a pair
forces two overlapping sets of out-neighbors with incompatible degrees.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z V : Finset α}
    {m r : ℕ}

namespace Triple
variable (h : Triple R X Y Z V m r)
include h

/-- Every out-neighbor in Z of a vertex receiving more than m-r
arcs from Y must make up the resulting shortage by sending to X. -/
theorem witness (bad : ¬ Safe R X Y (m-r)) :
    ∃ v ∈ X, (out R Y v).card = 0 ∧ m-r < (out (flip R) Y v).card ∧ m-r ≤ (out R Z v).card ∧
      ∀ z ∈ out R Z v, m-2*r+1 ≤ (out R X z).card := by
  unfold Safe at bad
  push Not at bad
  obtain ⟨v,hv,zero,big⟩ := bad
  have rowv := h.row hv
  have := h.large
  refine ⟨v,hv,zero,big,by omega,?_⟩
  intro z hz
  obtain ⟨hzZ,e⟩ := mem_filter.mp hz
  have := avoid_arc h.rot.sub h.sy h.f (h.sub hv) (h.rot.rot.sub hzZ) e
  have := h.rot.rot.row hzZ
  omega

/-- When 4r ≤ m+2, all caps follow
without any restriction on edges between the parts. -/
theorem safe (quarter : 4*r ≤ m+2) : Safe R X Y (m-r) := by
  by_contra bad
  have hr := h.large
  obtain ⟨v,vx,_,big,a,high⟩ := h.witness bad
  have ub : (out (flip R) Y v).card ≤ m := (card_le_card (filter_subset _ _)).trans h.sy.le
  by_cases ok : Safe R Y Z (m-r)
  · obtain ⟨y,hyY,yv,av⟩ := h.strict_in ok vx big a
    have cy := h.rot.match_degree ok hyY
    have cx := h.swap.match_degree (h.reverse_safe bad) hyY
    have rowy := h.rot.row hyY
    exact clash h.sub h.rot.sub h.rot.rot.sub h.sx h.sz quarter hr h.f h.o vx
      hyY (h.o y (h.rot.sub hyY) v (h.sub vx) yv) a high (by omega) (by omega)
  · obtain ⟨w,wy,zero,_,aw,hw⟩ := h.rot.witness ok
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (out R Z v).card by omega)
    have hzZ := (mem_filter.mp hz).1
    have cz := h.rot.swap.match_degree (h.rot.reverse_safe ok) hzZ
    have bz := high z hz
    have miss : ¬ R w z := by
      intro e
      have hz' : z ∈ out R Z w := mem_filter.mpr ⟨hzZ,e⟩
      have := card_pos.mpr ⟨z,hz'⟩
      omega
    exact clash h.rot.sub h.rot.rot.sub h.sub h.sy h.sx quarter hr h.f h.o wy
      hzZ miss aw hw (by omega) (by omega)

theorem in_cap (quarter : 4*r ≤ m+2) {x : α} (hx : x ∈ X) :
    (out (flip R) V x).card ≤ m := by
  have u : out (flip R) V x =
      out (flip R) X x ∪ out (flip R) Y x ∪ out (flip R) Z x := by
    unfold out
    rw [← h.cover, filter_union, filter_union]
  rw [u]
  have c := card_union_le (out (flip R) X x ∪ out (flip R) Y x) (out (flip R) Z x)
  have b := card_union_le (out (flip R) X x) (out (flip R) Y x)
  have := (h.rx x hx).2
  have := h.match_degree (h.safe quarter) hx
  have k := h.rot.rot.swap
  have := k.match_degree (k.safe quarter) hx
  have := h.row hx
  have := h.large
  omega

theorem impossible (quarter : 4*r ≤ m+2) : False := by
  have pos := h.large
  have total := h.total
  refine triangle_capped (card_pos.mp (by omega)) h.o h.d ?_ h.f
  intro v hv
  have cap : (out (flip R) V v).card ≤ m := by
    rw [← h.cover,mem_union,mem_union] at hv
    rcases hv with (x|y)|z
    · exact h.in_cap quarter x
    · exact h.rot.in_cap quarter y
    · exact h.rot.rot.in_cap quarter z
  omega

end Triple

/-- The cross edges are completely arbitrary. The expansion hypothesis
refers only to sets and edges inside each of the three parts. -/
theorem triangle_three_expanding
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (sx : X.card = m) (sy : Y.card = m) (sz : Z.card = m) (pos : 0 < m)
    (quarter : 4*r ≤ m+2) (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z))
    (rx : Reg R X r) (ry : Reg R Y r) (rz : Reg R Z r)
    (ex : Expands R X r) (ey : Expands R Y r) (ez : Expands R Z r) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  have total : (X ∪ Y ∪ Z).card = 3*m := by
    rw [card_union_of_disjoint rest, card_union_of_disjoint xy, sx, sy, sz]
    omega
  intro f
  have hr : 3*r < m := by
    by_contra! no
    have sub : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
    apply triangle_semidegree (card_pos.mp (sx.symm ▸ pos)) (o.sub sub) _ _ (f.sub sub)
    · intro x hx
      rw [(rx x hx).1,sx]
      exact no
    · intro x hx
      rw [(rx x hx).2,sx]
      exact no
  have h : Triple R X Y Z (X ∪ Y ∪ Z) m r :=
    ⟨rfl,total,sx,sy,sz,hr,o,d,f,rx,ry,rz,ex,ey,ez⟩
  exact h.impossible quarter

/-- Three transitive parts of the same prime order and internal degree. -/
theorem triangle_three_prime
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (sx : X.card = m) (sy : Y.card = m) (sz : Z.card = m) (pr : Nat.Prime m)
    (quarter : 4*r ≤ m+2) (o : Oriented R (X ∪ Y ∪ Z)) (d : MinThird R (X ∪ Y ∪ Z))
    (rx : Reg R X r) (ry : Reg R Y r) (rz : Reg R Z r)
    (tx : VT R X) (ty : VT R Y) (tz : VT R Z) :
    ¬ Free R (X ∪ Y ∪ Z) :=
  triangle_three_expanding xy rest sx sy sz pr.pos quarter o d rx ry rz
    (expands_prime (by rwa [sx]) (o.sub (subset_union_left.trans subset_union_left)) tx rx)
    (expands_prime (by rwa [sy]) (o.sub (subset_union_right.trans subset_union_left)) ty ry)
    (expands_prime (by rwa [sz]) (o.sub subset_union_right) tz rz)

end CH

#print axioms CH.Triple.witness
#print axioms CH.Triple.safe
#print axioms CH.triangle_three_expanding
#print axioms CH.triangle_three_prime
