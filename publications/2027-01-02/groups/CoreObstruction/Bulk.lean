import Std

/- lem:bulk. Integer-valued minor lower bounds, with the
   superadditivity of lower bounds supplied by the matrix model.
   The use of lower-bound predicates permits singular powers. -/
namespace Bulk

theorem periodBound (lb : Nat → Int → Prop)
    (product : ∀ n k x y, lb n x → lb k y → lb (n+k) (x+y))
    (m s : Nat) (base : lb 0 0) (period : lb m s) :
    ∀ u : Nat, lb (u*m) ((u : Int)*s) := by
  intro u
  induction u with
  | zero => simpa using base
  | succ k ih =>
    have step := product (k*m) m ((k : Int)*s) s ih period
    simpa [Nat.succ_mul, Int.natCast_succ, Int.add_mul] using step

theorem bulkRotation {m d q T h s : Nat}
    (lb : Nat → Int → Prop)
    (product : ∀ n k x y, lb n x → lb k y → lb (n+k) (x+y))
    (base : lb 0 0) (period : lb m s)
    (short : ∀ v, v < m → lb v (-((q : Int)*v*d)))
    (upper : ∀ j, 0 < j → j*h+d ≤ m →
        ∀ z, lb (j*T) z → z ≤ ((q-1 : Nat) : Int)*j*d)
    (hm : 0 < m) :
    ∀ j, 0 < j → j*h+d ≤ m →
      j*(T*s) ≤ j*((q-1)*m*d) + (q*m*d+s)*(j*T%m) := by
  intro j hj small
  let u := j*T/m
  let v := j*T%m
  have md := Nat.div_add_mod (j*T) m
  have ve : v < m := Nat.mod_lt _ hm
  have eq : u*m+v=j*T := by simpa [u,v,Nat.mul_comm] using md
  have l := product (u*m) v ((u : Int)*s) (-((q : Int)*v*d))
    (periodBound lb product m s base period u) (short v ve)
  rw [eq] at l
  have up := upper j hj small _ l
  have up' : u*s ≤ (q-1)*j*d+q*v*d := by
    have b : (u : Int)*s ≤ ((q-1 : Nat) : Int)*j*d + (q : Int)*v*d := by omega
    exact Int.ofNat_le.mp (by simpa only [Int.natCast_mul, Int.natCast_add] using b)
  have mul := Nat.mul_le_mul_right m up'
  change j*(T*s) ≤ j*((q-1)*m*d)+(q*m*d+s)*v
  have e1 : (u*m+v)*s = j*(T*s) := by rw [eq, Nat.mul_assoc]
  have e2 : (u*m+v)*s = (u*s)*m+v*s := by rw [Nat.add_mul]; ac_rfl
  have e3 : ((q-1)*j*d+q*v*d)*m+v*s =
      j*((q-1)*m*d)+(q*m*d+s)*v := by
    simp only [Nat.add_mul]
    ac_rfl
  omega

theorem clearedGap {m d q T h s gap : Nat}
    (rot : ∀ j, 0 < j → j*h+d ≤ m →
      j*(T*s) ≤ j*((q-1)*m*d)+(q*m*d+s)*(j*T%m))
    (gapDef : T*s = (q-1)*m*d+gap)
    {j : Nat} (hj : 0 < j) (small : j*h+d ≤ m) :
      j*gap ≤ (q*m*d+s)*(j*T%m) := by
  have hh := rot j hj small
  rw [gapDef, Nat.mul_add] at hh
  omega

theorem positiveDeficit {m d q T h s gap : Nat}
    (hm : 0 < m) (dg : d ≤ m) (pos : 0 < gap)
    (rot : ∀ j, 0 < j → j*h+d ≤ m →
      j*(T*s) ≤ j*((q-1)*m*d)+(q*m*d+s)*(j*T%m))
    (gapDef : T*s = (q-1)*m*d+gap) :
    0 < h := by
  apply Nat.pos_of_ne_zero
  intro hz
  have g := clearedGap rot gapDef hm (show m*h+d ≤ m by simpa [hz] using dg)
  rw [Nat.mul_mod_right, Nat.mul_zero] at g
  have e := Nat.mul_pos hm pos
  omega

theorem shortBound (lb : Nat → Int → Prop)
    (product : ∀ n k x y, lb n x → lb k y → lb (n+k) (x+y))
    (q d : Nat) (base : lb 0 0) (one : lb 1 (-((q : Int)*d))) :
    ∀ v : Nat, lb v (-((q : Int)*v*d)) := by
  intro v
  induction v with
  | zero => simpa using base
  | succ v ih =>
    have p := product v 1 (-((q : Int)*v*d)) (-((q : Int)*d)) ih one
    rw [Int.natCast_succ, Int.mul_add, Int.add_mul, Int.mul_one, Int.neg_add]
    exact p

theorem sumTerms {X : Type} (zero : X) (add : X → X → X) (good : X → Int → Prop)
    (gz : ∀ z, good zero z) (ga : ∀ x y z, good x z → good y z → good (add x y) z)
    (xs : List X) (z : Int) (terms : ∀ x, x ∈ xs → good x z) :
    good (xs.foldr add zero) z := by
  induction xs with
  | nil => exact gz z
  | cons x xs ih =>
    exact ga _ _ z (terms x (by simp)) (ih (fun y hy => terms y (by simp [hy])))

theorem productTerms {X : Type} (zero : X) (add mul : X → X → X)
    (good : X → Int → Prop)
    (gz : ∀ z, good zero z) (ga : ∀ x y z, good x z → good y z → good (add x y) z)
    (gm : ∀ x y a b, good x a → good y b → good (mul x y) (a+b))
    (xs : List (X × X)) (a b : Int)
    (terms : ∀ p, p ∈ xs → good p.1 a ∧ good p.2 b) :
    good ((xs.map (fun p => mul p.1 p.2)).foldr add zero) (a+b) := by
  apply sumTerms zero add good gz ga
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact gm p.1 p.2 a b (terms p hp).1 (terms p hp).2

theorem rationalBulk {m d q T j s a den : Nat}
    (hd : 0 < d)
    (margin : d*a ≤ den*s)
    (rot : j*(T*s) ≤ j*((q-1)*m*d)+(q*m*d+s)*(j*T%m)) :
    j*T*a ≤ j*((q-1)*m*den)+(q*m*den+a)*(j*T%m) := by
  let v := j*T%m
  have vv : v ≤ j*T := Nat.mod_le _ _
  have sub : j*T = (j*T-v)+v := by omega
  change j*(T*s) ≤ j*((q-1)*m*d)+(q*m*d+s)*v at rot
  have eq1 : j*(T*s) = (j*T-v)*s+v*s := by
    rw [← Nat.mul_assoc]; conv => lhs; rw [sub, Nat.add_mul]
  have eq2 : (q*m*d+s)*v = q*m*d*v+v*s := by rw [Nat.add_mul, Nat.mul_comm s v]
  have u : (j*T-v)*s ≤ j*((q-1)*m*d)+q*m*d*v := by omega
  have u1 := Nat.mul_le_mul_right den u
  have u2 := Nat.mul_le_mul_left (j*T-v) margin
  have u3 : ((j*T-v)*a)*d ≤ (j*((q-1)*m*den)+q*m*den*v)*d := by
    have l : ((j*T-v)*a)*d = (j*T-v)*(d*a) := by ac_rfl
    have z : (j*T-v)*(den*s) = ((j*T-v)*s)*den := by ac_rfl
    have r : (j*((q-1)*m*d)+q*m*d*v)*den =
        (j*((q-1)*m*den)+q*m*den*v)*d := by
      simp only [Nat.add_mul]; ac_rfl
    rw [l, ←r]; rw [z] at u2
    exact Nat.le_trans u2 u1
  have u4 := Nat.le_of_mul_le_mul_right u3 hd
  change j*T*a ≤ j*((q-1)*m*den)+(q*m*den+a)*v
  rw [Nat.add_mul]
  have ee : j*T*a = (j*T-v)*a + a*v := by
    conv => lhs; rw [sub, Nat.add_mul, Nat.mul_comm v a]
  omega

end Bulk

#print axioms Bulk.periodBound
#print axioms Bulk.bulkRotation
#print axioms Bulk.clearedGap
#print axioms Bulk.positiveDeficit
#print axioms Bulk.shortBound
#print axioms Bulk.sumTerms
#print axioms Bulk.productTerms
#print axioms Bulk.rationalBulk
