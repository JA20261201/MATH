import CHUnevenOne
import CHUnevenTwo
import CHWeakArithmetic

/-!
# Three parts at the rounded one-third threshold

The largest part has order q = ceil(n/3) and degree r. A part of
order q-t can have degree anywhere from r-t to r. In the q-2 case
the boundary needed in that part can be strictly below its degree.
-/
open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α : Type*} [DecidableEq α] {R : α → α → Prop}
    {X Y Z : Finset α} {q r a b : ℕ}

/-- The two smaller parts are listed in nondecreasing order.
There are no hypotheses about the pattern of cross edges. -/
theorem triangle_three_rounded
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (ord : X.card ≤ Y.card) (top : Y.card ≤ Z.card) (sz : Z.card = q) (pos : 0 < q)
    (third : ((X ∪ Y ∪ Z).card + 2) / 3 = q)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (ax : a ≤ r) (ay : b ≤ r) (lo : X.card+r ≤ q+a) (lo' : Y.card+r ≤ q+b)
    (rx : Reg R X a) (ry : Reg R Y b) (rz : Reg R Z r)
    (ex : Expands R X (Needed X.card (q-r) r a))
    (ey : Expands R Y (Needed Y.card (q-r) r b)) (ez : Expands R Z r) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have hr : 3*r < q := by
    by_contra! no
    have sub : Z ⊆ X ∪ Y ∪ Z := subset_union_right
    apply triangle_semidegree (card_pos.mp (sz.symm ▸ pos)) (o.sub sub) _ _ (f.sub sub)
    · intro z hz
      rwa [(rz z hz).1,sz]
    · intro z hz
      rwa [(rz z hz).2,sz]
  have full (m : ℕ) (eq : m = q) : Needed m (q-r) r r = r := by
    rw [Needed,ite_eq_left rfl]
    omega
  have h : Uneven R X Y Z (X ∪ Y ∪ Z) (q-r) r := by
    refine ⟨rfl,o,f,?_,by omega,⟨a,ax,by omega,rx,ex⟩,⟨b,ay,by omega,ry,ey⟩,
      ⟨r,le_rfl,by omega,rz,?_⟩⟩
    · intro v hv
      have := deg v hv
      omega
    · rwa [full _ sz]
  rw [card_union_of_disjoint rest,card_union_of_disjoint xy] at third
  by_cases sx : X.card = q
  · have sy : Y.card = q := by omega
    have ea : a = r := by omega
    have eb : b = r := by omega
    subst a b
    rw [full _ sx] at ex
    rw [full _ sy] at ey
    exact triangle_three_expanding_all xy rest sx sy sz pos o deg rx ry rz ex ey ez f
  by_cases sy : Y.card = q
  · exact h.one_small (by omega) (by omega) (by omega) (by omega)
  exact h.two_small (by omega) (by omega) (by omega)

/-- A version with purely numerical tests on vertex-transitive parts. -/
theorem triangle_three_rounded_arithmetic
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (ord : X.card ≤ Y.card) (top : Y.card ≤ Z.card) (sz : Z.card = q) (pos : 0 < q)
    (third : ((X ∪ Y ∪ Z).card + 2) / 3 = q)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (ax : a ≤ r) (ay : b ≤ r) (lo : X.card+r ≤ q+a) (lo' : Y.card+r ≤ q+b)
    (rx : Reg R X a) (ry : Reg R Y b) (rz : Reg R Z r)
    (tx : VT R X) (ty : VT R Y) (tz : VT R Z)
    (cx : Allows X.card a (Needed X.card (q-r) r a))
    (cy : Allows Y.card b (Needed Y.card (q-r) r b)) (cz : Allows Z.card r r) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  intro f
  have xs : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have ys : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  have zs : Z ⊆ X ∪ Y ∪ Z := subset_union_right
  exact triangle_three_rounded xy rest ord top sz pos third o deg ax ay lo lo' rx ry rz
    (expands_allowed cx (o.sub xs) (f.sub xs) tx rx)
    (expands_allowed cy (o.sub ys) (f.sub ys) ty ry)
    (expands_allowed cz (o.sub zs) (f.sub zs) tz rz) f

/-- A degree-five 16-vertex part need not expand by five.
Four suffices here, independently of any external density bound. -/
theorem triangle_16_18_18
    (xy : Disjoint X Y) (rest : Disjoint (X ∪ Y) Z)
    (sx : X.card = 16) (sy : Y.card = 18) (sz : Z.card = 18)
    (o : Oriented R (X ∪ Y ∪ Z)) (deg : MinThird R (X ∪ Y ∪ Z))
    (rx : Reg R X 5) (ry : Reg R Y 5) (rz : Reg R Z 5)
    (tx : VT R X) (ty : VT R Y) (tz : VT R Z) :
    ¬ Free R (X ∪ Y ∪ Z) := by
  have third : ((X ∪ Y ∪ Z).card + 2) / 3 = 18 := by
    rw [card_union_of_disjoint rest,card_union_of_disjoint xy,sx,sy,sz]
  exact triangle_three_rounded_arithmetic xy rest (by omega) (by omega) sz (by decide)
    third o deg le_rfl le_rfl (by omega) (by omega) rx ry rz tx ty tz
    (by rw [sx]; exact allows_16_5_4) (by rw [sy]; exact allows_18_5_5)
    (by rw [sz]; exact allows_18_5_5)

end CH

#print axioms CH.triangle_three_rounded
#print axioms CH.triangle_three_rounded_arithmetic
#print axioms CH.triangle_16_18_18
