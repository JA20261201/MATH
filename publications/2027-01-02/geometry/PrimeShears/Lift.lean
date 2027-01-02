import Std

/-! Lifting along socle gluing. The source and target are nonunital
radicals with explicit additive and multiplicative operations. The
baseline radical isomorphism is assembled from the matched factors.
The auxiliary tangent chart, the annihilating kernel of gluing, and
the functional and scalar multiplication used to prescribe a
correction are supplied as data. -/
namespace Lift
structure GroupLaws (V : Type) [Zero V] [Add V] [Neg V] : Prop where
  za : ∀ x : V, 0+x=x
  az : ∀ x : V, x+0=x
  comm : ∀ x y : V, x+y=y+x
  assoc : ∀ x y z : V, (x+y)+z=x+(y+z)
  na : ∀ x : V, -x+x=0

variable {V : Type} [Zero V] [Add V] [Neg V]
theorem cancel (A : GroupLaws V) {x a b : V} (h : x+a=x+b) : a=b := by
  have h' := congrArg (fun y => -x+y) h
  rwa [← A.assoc, ← A.assoc, A.na, A.za, A.za] at h'

theorem an (A : GroupLaws V) (x : V) : x + -x=0 := by rw [A.comm, A.na]
theorem nz (A : GroupLaws V) : -(0:V)=0 := by rw [← A.az (-(0:V)), A.na]
theorem swap (A : GroupLaws V) (x y u v : V) :
    (x+y)+(u+v)=(x+u)+(y+v) := by
  rw [A.assoc x, ← A.assoc y, A.comm y u, A.assoc u, ← A.assoc x]
theorem negadd (A : GroupLaws V) (x y : V) : -(x+y) = -x + -y := by
  apply cancel A (x := x+y)
  rw [an A, swap A, an A, an A, A.za]
theorem sub_rec (A : GroupLaws V) (x y : V) : y + (x + -y) = x := by
  rw [A.comm x, ← A.assoc, an A, A.za]

variable {X Y T Z : Type}
    [Zero X] [Add X] [Neg X] [Mul X]
    [Zero Y] [Add Y] [Neg Y] [Mul Y]
    [Zero T] [Add T] [Neg T]
    [Zero Z] [Add Z] [Neg Z]

def Square (x : X) : Prop :=
  ∀ U : X → Prop, U 0 → (∀ a b, U a → U b → U (a+b)) →
    (∀ a, U a → U (-a)) → (∀ a b, U (a*b)) → U x

structure Model (X Y T Z : Type)
    [Zero X] [Add X] [Neg X] [Mul X]
    [Zero Y] [Add Y] [Neg Y] [Mul Y]
    [Zero T] [Add T] [Neg T]
    [Zero Z] [Add Z] [Neg Z] where
  xg : GroupLaws X
  yg : GroupLaws Y
  tg : GroupLaws T
  zg : GroupLaws Z
  distL : ∀ a b c : Y, (a+b)*c=a*c+b*c
  distR : ∀ a b c : Y, a*(b+c)=a*b+a*c
  H : X → Y
  H_zero : H 0=0
  H_add : ∀ a b, H (a+b)=H a+H b
  H_neg : ∀ a, H (-a)= -H a
  H_mul : ∀ a b, H (a*b)=H a*H b
  H_inj : Function.Injective H
  H_surj : Function.Surjective H
  gl : Y → Z
  gl_zero : gl 0=0
  gl_add : ∀ a b, gl (a+b)=gl a+gl b
  gl_neg : ∀ a, gl (-a)= -gl a
  annihL : ∀ {b}, gl b=0 → ∀ a, b*a=0
  annihR : ∀ {b}, gl b=0 → ∀ a, a*b=0
  pi : X → T
  pi_zero : pi 0=0
  pi_add : ∀ a b, pi (a+b)=pi a+pi b
  pi_neg : ∀ a, pi (-a)= -pi a
  pi_mul : ∀ a b, pi (a*b)=0
  pi_onto : Function.Surjective pi
  pi_kernel : ∀ a, pi a=0 → Square a
  soc_square : ∀ a, gl (H a)=0 → Square a
  g : X
  b : Y
  b_in : gl b=0

namespace Model
variable (D : Model X Y T Z)

structure Correction where
  L : T → Y
  zero : L 0=0
  add : ∀ a b, L (a+b)=L a+L b
  into : ∀ t, D.gl (L t)=0

structure Candidate where
  F : X → Y
  zero : F 0=0
  add : ∀ a b, F (a+b)=F a+F b
  neg : ∀ a, F (-a)= -F a
  mul : ∀ a b, F (a*b)=F a*F b
  agrees : ∀ a, D.gl (F a)=D.gl (D.H a)

/-- The characterizing integer relation is that F(g) is H(g)+b. -/
def IsLift (F : D.Candidate) : Prop := F.F D.g = D.H D.g + D.b

theorem pi_square {x : X} (h : Square x) : D.pi x=0 :=
  h (fun a => D.pi a=0) D.pi_zero
    (fun a b ha hb => by rw [D.pi_add,ha,hb,D.tg.za])
    (fun a ha => by rw [D.pi_neg,ha,nz D.tg])
    D.pi_mul

def shifted (C : D.Correction) (x : X) : Y := D.H x + C.L (D.pi x)

theorem shifted_add (C : D.Correction) (x y : X) :
    D.shifted C (x+y)=D.shifted C x+D.shifted C y := by
  unfold shifted
  rw [D.H_add,D.pi_add,C.add,swap D.yg]

theorem shifted_zero (C : D.Correction) : D.shifted C 0=0 := by
  unfold shifted
  rw [D.H_zero,D.pi_zero,C.zero,D.yg.za]

theorem shifted_neg (C : D.Correction) (x : X) :
    D.shifted C (-x)= -D.shifted C x := by
  apply cancel D.yg (x:=D.shifted C x)
  rw [← D.shifted_add, an D.xg, D.shifted_zero, an D.yg]

theorem shifted_agrees (C : D.Correction) (x : X) :
    D.gl (D.shifted C x)=D.gl (D.H x) := by
  unfold shifted
  rw [D.gl_add,C.into,D.zg.az]

theorem shifted_mul (C : D.Correction) (x y : X) :
    D.shifted C (x*y)=D.shifted C x*D.shifted C y := by
  unfold shifted
  rw [D.H_mul,D.pi_mul,C.zero,D.yg.az,D.distL,D.distR,D.distR,
    D.annihR (C.into _) _, D.annihL (C.into _) _, D.annihL (C.into _) _,
    D.yg.za,D.yg.az,D.yg.az]

theorem shifted_inj (C : D.Correction) : Function.Injective (D.shifted C) := by
  intro x y h
  have hsub : D.gl (D.H (x + -y))=0 := by
    have e := congrArg D.gl h
    rw [D.shifted_agrees, D.shifted_agrees] at e
    rw [D.H_add,D.H_neg,D.gl_add,D.gl_neg,e,an D.zg]
  have hp : D.pi (x + -y)=0 := D.pi_square (D.soc_square _ hsub)
  have e : D.pi x = D.pi y := by
    have := congrArg (fun z => z + D.pi y) hp
    rw [D.pi_add,D.pi_neg,D.tg.assoc,D.tg.na,D.tg.az,D.tg.za] at this
    exact this
  unfold shifted at h
  rw [e,D.yg.comm (D.H x),D.yg.comm (D.H y)] at h
  exact D.H_inj (cancel D.yg h)

theorem shifted_surj (C : D.Correction) : Function.Surjective (D.shifted C) := by
  intro y
  obtain ⟨x, hx⟩ := D.H_surj y
  obtain ⟨z, hz⟩ := D.H_surj (C.L (D.pi x))
  have hp : D.pi z=0 := D.pi_square (D.soc_square z (hz ▸ C.into (D.pi x)))
  refine ⟨x + -z, ?_⟩
  unfold shifted
  rw [D.H_add,D.H_neg,D.pi_add,D.pi_neg,hp,nz D.tg,D.tg.az,hz,
    D.yg.assoc,D.yg.na,D.yg.az,hx]

def candidate (C : D.Correction) : D.Candidate where
  F := D.shifted C
  zero := D.shifted_zero C
  add := D.shifted_add C
  neg := D.shifted_neg C
  mul := D.shifted_mul C
  agrees := D.shifted_agrees C

theorem criterion (C : D.Correction) :
    D.IsLift (D.candidate C) ↔ C.L (D.pi D.g)=D.b :=
  ⟨cancel D.yg, fun h => congrArg (fun a => D.H D.g+a) h⟩

def delta (F : D.Candidate) (x : X) := F.F x + -D.H x

theorem delta_add (F : D.Candidate) (x y : X) :
    D.delta F (x+y)=D.delta F x+D.delta F y := by
  unfold delta
  rw [F.add,D.H_add,negadd D.yg,swap D.yg]

theorem delta_zero (F : D.Candidate) : D.delta F 0=0 := by
  unfold delta
  rw [F.zero,D.H_zero,an D.yg]

theorem delta_neg (F : D.Candidate) (x : X) :
    D.delta F (-x)= -D.delta F x := by
  apply cancel D.yg (x:=D.delta F x)
  rw [← D.delta_add, an D.xg,D.delta_zero,an D.yg]

theorem delta_into (F : D.Candidate) (x : X) :
    D.gl (D.delta F x)=0 := by
  unfold delta
  rw [D.gl_add,D.gl_neg,F.agrees,an D.zg]

theorem delta_rec (F : D.Candidate) (x : X) :
    D.H x+D.delta F x=F.F x := sub_rec D.yg _ _

theorem delta_mul (F : D.Candidate) (x y : X) : D.delta F (x*y)=0 := by
  have h : F.F (x*y)=D.H (x*y) := by
    rw [F.mul,D.H_mul,← D.delta_rec F x,← D.delta_rec F y,D.distL,D.distR,D.distR,
      D.annihR (D.delta_into F _) _,D.annihL (D.delta_into F _) _,
      D.annihL (D.delta_into F _) _,D.yg.za,D.yg.az,D.yg.az]
  unfold delta
  rw [h,an D.yg]

theorem delta_square (F : D.Candidate) {x : X} (h : Square x) :
    D.delta F x=0 :=
  h (fun a=>D.delta F a=0) (D.delta_zero F)
    (fun a b ha hb=>by rw [D.delta_add,ha,hb,D.yg.za])
    (fun a ha=>by rw [D.delta_neg,ha,nz D.yg]) (D.delta_mul F)

theorem delta_fiber (F : D.Candidate) {x y : X} (h : D.pi x=D.pi y) :
    D.delta F x=D.delta F y := by
  have hs : Square (x + -y) := D.pi_kernel _ (by rw [D.pi_add,D.pi_neg,h,an D.tg])
  have he := congrArg (fun a => a+D.delta F y) (D.delta_square F hs)
  rw [D.delta_add,D.delta_neg,D.yg.assoc,D.yg.na,D.yg.az,D.yg.za] at he
  exact he

noncomputable def correction (F : D.Candidate) : D.Correction where
  L t := D.delta F (Classical.choose (D.pi_onto t))
  zero := (D.delta_fiber F ((Classical.choose_spec (D.pi_onto 0)).trans D.pi_zero.symm)).trans (D.delta_zero F)
  add a b := by
    rw [← D.delta_add]
    apply D.delta_fiber
    rw [Classical.choose_spec (D.pi_onto (a+b)),D.pi_add,
      Classical.choose_spec (D.pi_onto a),Classical.choose_spec (D.pi_onto b)]
  into t := D.delta_into F _

theorem correction_apply (F : D.Candidate) (x : X) :
    (D.correction F).L (D.pi x)=D.delta F x :=
  D.delta_fiber F (Classical.choose_spec (D.pi_onto (D.pi x)))

theorem classify (F : D.Candidate) :
    ∃ C : D.Correction, (∀ x, F.F x=D.shifted C x) ∧
      (D.IsLift F ↔ C.L (D.pi D.g)=D.b) ∧
      ∀ C' : D.Correction, (∀ x, F.F x=D.shifted C' x) → ∀ t, C'.L t=C.L t := by
  refine ⟨D.correction F, ?_, ?_, ?_⟩
  · intro x
    unfold shifted
    rw [D.correction_apply,D.delta_rec]
  · unfold IsLift
    rw [← D.delta_rec F D.g, D.correction_apply]
    exact ⟨cancel D.yg, fun h=>congrArg (fun a=>D.H D.g+a) h⟩
  · intro C' h t
    obtain ⟨x,hx⟩:=D.pi_onto t
    rw [← hx,D.correction_apply]
    apply cancel D.yg (x := D.H x)
    rw [D.delta_rec, h x]
    rfl

def zeroCorrection : D.Correction where
  L := fun _=>0
  zero := rfl
  add := fun _ _=> (D.yg.za 0).symm
  into := fun _=>D.gl_zero

/-- Active case: from a tangent linear functional nonzero on tau,
normalized value 1, multiply its values by the prescribed kernel
element b. Only the resulting scalar action on b is needed here. -/
structure Functional (k : Type) [Zero k] [One k] [Add k] where
  alpha : T → k
  alpha_zero : alpha 0=0
  alpha_add : ∀ a b, alpha (a+b)=alpha a+alpha b
  normalized : alpha (D.pi D.g)=1
  scale : k → Y
  scale_zero : scale 0=0
  scale_add : ∀ a b, scale (a+b)=scale a+scale b
  scale_one : scale 1=D.b
  scale_into : ∀ a, D.gl (scale a)=0

def functionalCorrection {k : Type} [Zero k] [One k] [Add k]
    (A : D.Functional k) : D.Correction where
  L := fun a=>A.scale (A.alpha a)
  zero := by rw [A.alpha_zero,A.scale_zero]
  add a b := by rw [A.alpha_add,A.scale_add]
  into t := A.scale_into _

theorem lifting_active {k : Type} [Zero k] [One k] [Add k]
    (A : D.Functional k) :
    ∃ F : D.Candidate, D.IsLift F ∧ (Function.Injective F.F ∧ Function.Surjective F.F) := by
  let C:=D.functionalCorrection A
  refine ⟨D.candidate C, ?_, ⟨D.shifted_inj C, D.shifted_surj C⟩⟩
  apply (D.criterion C).mpr
  change A.scale (A.alpha (D.pi D.g))=D.b
  rw [A.normalized,A.scale_one]

theorem lifting_inactive (h : D.pi D.g=0) :
    (∃ F : D.Candidate, D.IsLift F ∧ (Function.Injective F.F ∧ Function.Surjective F.F)) ↔ D.b=0 := by
  constructor
  · rintro ⟨F,hF,_⟩
    obtain ⟨C,_,hc,_⟩:=D.classify F
    have e:=hc.mp hF
    rw [h,C.zero] at e
    exact e.symm
  · intro hB
    let C:=D.zeroCorrection
    exact ⟨D.candidate C,(D.criterion C).mpr hB.symm,⟨D.shifted_inj C,D.shifted_surj C⟩⟩

end Model
end Lift

#print axioms Lift.cancel
#print axioms Lift.an
#print axioms Lift.nz
#print axioms Lift.swap
#print axioms Lift.negadd
#print axioms Lift.sub_rec
#print axioms Lift.Square
#print axioms Lift.Model.IsLift
#print axioms Lift.Model.pi_square
#print axioms Lift.Model.shifted
#print axioms Lift.Model.shifted_add
#print axioms Lift.Model.shifted_zero
#print axioms Lift.Model.shifted_neg
#print axioms Lift.Model.shifted_agrees
#print axioms Lift.Model.shifted_mul
#print axioms Lift.Model.shifted_inj
#print axioms Lift.Model.shifted_surj
#print axioms Lift.Model.candidate
#print axioms Lift.Model.criterion
#print axioms Lift.Model.delta
#print axioms Lift.Model.delta_add
#print axioms Lift.Model.delta_zero
#print axioms Lift.Model.delta_neg
#print axioms Lift.Model.delta_into
#print axioms Lift.Model.delta_rec
#print axioms Lift.Model.delta_mul
#print axioms Lift.Model.delta_square
#print axioms Lift.Model.delta_fiber
#print axioms Lift.Model.correction
#print axioms Lift.Model.correction_apply
#print axioms Lift.Model.classify
#print axioms Lift.Model.zeroCorrection
#print axioms Lift.Model.functionalCorrection
#print axioms Lift.Model.lifting_active
#print axioms Lift.Model.lifting_inactive
