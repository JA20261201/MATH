import CHBothQuotients

/-!
# A common target for all witnesses at a saturated contact

If a successor of an extra vertex has all its internal successors
among that same set, maximality of the witness cut forces it to receive
an arc from every witness.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH.Remainder

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z V B : Finset α} {P S : Finset (Finset α)} {r u a k : ℕ} {z : α}

theorem lift_target (l : LexPartition R X P r u a k) (sp : S ⊆ P)
    (eq : S.biUnion id = B) {J : Finset α} (hj : J ∈ S)
    (close : out (blockEdge R) P J ⊆ S) :
    ∃ v ∈ B, out R X v ⊆ B := by
  have sub (K : Finset α) (hk : K ∈ S) : K ⊆ B := by
    rw [← eq]
    exact fun x hx => mem_biUnion.mpr ⟨K,hk,hx⟩
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < J.card by
    rw [(l.part J (sp hj)).2.1]
    have := l.inner_pos
    omega)
  refine ⟨v,sub J hj hv,?_⟩
  intro w hw
  obtain ⟨wx,vw⟩ := mem_filter.mp hw
  obtain ⟨K,hk,wk⟩ := l.cover w wx
  by_cases e : J = K
  · exact sub K (e ▸ hj) wk
  exact sub K (close (mem_filter.mpr ⟨hk, e,v,hv,w,wk,vw⟩)) wk

theorem common_target (xv : X ⊆ V) (yv : Y ⊆ V) (zv : Z ⊆ V)
    (o : Oriented R V) (f : Free R V) (tz : Z.card = 3) (hz : z ∈ Z)
    (cap : ∀ {D E : Finset α}, D ⊆ X → E ⊆ X → Gap R D E → D.Nonempty → E.Nonempty →
      D.card+E.card ≤ 20)
    {v : α} (hv : v ∈ out R X z) (close : out R X v ⊆ out R X z) :
    witnesses R X Y Z 9 1 ⊆ out (flip R) Y v := by
  intro w hw
  obtain ⟨wy,_,b,c⟩ := mem_filter.mp hw
  obtain ⟨vx,zv'⟩ := mem_filter.mp hv
  have wz : R w z := (mem_filter.mp (witness_subset tz hz hw)).2
  have sep (x : α) (hx : x ∈ out R X z) : x ∉ out (flip R) X w := by
    intro h
    obtain ⟨xx,zx⟩ := mem_filter.mp hx
    exact f w (yv wy) z (zv hz) x (xv xx) wz zx (mem_filter.mp h).2
  refine mem_filter.mpr ⟨wy,?_⟩
  change R w v
  by_contra no
  have gap := vertex_gap o f xv (yv wy)
  have larger : Gap R (insert v (out R X w)) (out (flip R) X w) := by
    constructor
    · exact disjoint_insert_left.mpr ⟨sep v hv,gap.1⟩
    intro p hp q hq pq
    rcases mem_insert.mp hp with e|e
    · subst p
      exact sep q (close (mem_filter.mpr ⟨(mem_filter.mp hq).1,pq⟩)) hq
    exact gap.2 p e q hq pq
  have h := cap (D := insert v (out R X w)) (E := out (flip R) X w)
    (insert_subset vx (filter_subset _ _)) (filter_subset _ _) larger
    (insert_nonempty _ _) (card_pos.mp (by omega))
  have miss : v ∉ out R X w := fun h => no (mem_filter.mp h).2
  rw [card_insert_of_notMem miss] at h
  omega

end CH.Remainder
#print axioms CH.Remainder.lift_target
#print axioms CH.Remainder.common_target
