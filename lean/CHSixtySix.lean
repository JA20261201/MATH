import CHSixtySixPoint
import CHSevenFibers
import CHSevenTriple
import CHCommonTarget

/-!
# The first residual order is impossible

The common target in the first interior receives all twelve or more
witnesses. It has at least eleven successors in the second interior,
outside the three fibers containing the witnesses. Six fibers would be
needed for this separated pair, but only five are available.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH
namespace Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V : Finset α} {P : Finset (Finset α)} {r s u : ℕ}

private theorem precise_cut (l : LexPartition R X P r u 1 2)
    (o : Oriented R V) (f : Free R V) (xs : X ⊆ V) (zs : Z ⊆ V)
    (lo : 1 ≤ u) (hi : u ≤ 2) (z : α) (hz : z ∈ Z)
    (b : 0 < (out R X z).card) (x : 0 < (out (flip R) X z).card) :
    (out R X z).card+(out (flip R) X z).card ≤ 5*(3+u) ∧
      ((out R X z).card+(out (flip R) X z).card = 5*(3+u) → 3+u ∣ (out R X z).card) := by
  have bs : out R X z ⊆ X := filter_subset _ _
  have cs : out (flip R) X z ⊆ X := filter_subset _ _
  have gap := vertex_gap o f xs (zs hz)
  refine ⟨l.seven_size bs cs gap (card_pos.mp b) (card_pos.mp x),?_⟩
  intro eq
  obtain ⟨S,_,_,_,_,_,_,card,_⟩ := l.seven_fibers (o.sub xs) (f.sub xs)
    lo hi bs cs gap (card_pos.mp b) (card_pos.mp x) eq
  exact ⟨S.card,card.trans (Nat.mul_comm _ _)⟩

private theorem impossible_66 (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (gx : Reg R X r) (gy : Reg R Y s)
    (tz : Z.card = 3) (f : Free R (X ∪ Y ∪ Z))
    (h : TwoQuotients R X Y r s) (sum : X.card+Y.card = 63) : False := by
  obtain ⟨sx,sy,rfl,rfl,⟨P,p⟩,⟨Q,q⟩⟩ := h.at_66 sum
  have xv : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have yv : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zv : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  obtain ⟨z,hz,b,d,x,y,_,many⟩ := perfect_extra xy rest o deg tx ty gx gy sx sy tz f
    (precise_cut p o f xv zv (by decide) (by decide))
    (precise_cut q o f yv zv (by decide) (by decide))
  obtain ⟨S,T,sp,tp,gap,eq,_,sb,tc⟩ :=
    p.seven_fibers (B := out R X z) (C := out (flip R) X z)
      (o.sub xv) (f.sub xv) (by decide) (by decide)
      (filter_subset _ _) (filter_subset _ _) (vertex_gap o f xv (zv hz))
      (card_pos.mp (by omega)) (card_pos.mp (by omega)) (by omega)
  obtain ⟨J,hj,close⟩ := seven_triple p.oriented p.free p.transitive p.regular
    p.order sp tp gap (by omega) (by omega)
  obtain ⟨v,hv,inside⟩ := lift_target p sp eq hj close
  have sub := common_target xv yv zv o f tz hz (fun ds es g nb nc =>
    p.seven_size ds es g nb nc) hv inside
  obtain ⟨vx,zv'⟩ := mem_filter.mp hv
  have few : (out R Z v).card < Z.card := by
    apply card_lt_card
    refine (ssubset_iff_of_subset (filter_subset _ _)).mpr ⟨z,hz,fun e => ?_⟩
    exact o z (zv hz) v (xv vx) zv' (mem_filter.mp e).2
  have sent : 11 ≤ (out R Y v).card := by
    have t := deg v (xv vx)
    have := (gx v vx).1
    unfold out at t few this ⊢
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,filter_union,
      card_union_of_disjoint (disjoint_filter_filter rest),filter_union,
      card_union_of_disjoint (disjoint_filter_filter xy)] at t
    omega
  obtain ⟨_,U,_,up,_,_,uc,_,_⟩ :=
    q.seven_fibers (B := out R Y z) (C := out (flip R) Y z)
      (o.sub yv) (f.sub yv) (by decide) (by decide)
      (filter_subset _ _) (filter_subset _ _) (vertex_gap o f yv (zv hz))
      (card_pos.mp (by omega)) (card_pos.mp (by omega)) (by omega)
  have avoid : Disjoint (out R Y v) (U.biUnion id) := by
    rw [uc]
    refine disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨wy,vw⟩ := mem_filter.mp hw
    exact f z (zv hz) v (xv vx) w (yv wy) zv' vw (mem_filter.mp hw').2
  have ws : witnesses R X Y Z 9 1 ⊆ U.biUnion id := by
    rw [uc]
    exact witness_subset tz hz
  have g := vertex_gap o f yv (xv vx)
  have sep : Gap R (out R Y v) (witnesses R X Y Z 9 1) :=
    ⟨Disjoint.mono (Subset.refl _) sub g.1,fun a ha c hc => g.2 a ha c (sub hc)⟩
  have := q.avoid_three up (filter_subset _ _) sent avoid ws sep
  omega

end Remainder
open Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop} {X Y Z : Finset α}

theorem triangle_three_extra_66
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (tz : Z.card = 3)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (tx : VT R X) (ty : VT R Y) (sum : X.card+Y.card = 63) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  obtain ⟨r,gx⟩ := tx.reg
  obtain ⟨s,gy⟩ := ty.reg
  intro f
  rcases three_extra_quotients xy rest nx ny tz o deg tx ty gx gy sum.ge f with h|h
  · exact impossible_66 xy rest o deg tx ty gx gy tz f h sum
  rw [union_comm X Y] at rest o deg f
  exact impossible_66 xy.symm rest o deg ty tx gy gx tz f h (by omega)

end CH
#print axioms CH.triangle_three_extra_66
