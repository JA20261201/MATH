import PrimaryGroupProfile

/-! The connecting map attached to 0 → ker f → A → B → 0 and multiplication
by p^t; its image has cardinal exactly the defect index in PrimaryGroupProfile.
Choice is used only to descend along a genuinely surjective homomorphism;
the value on any lift is proved by connecting_on_lift. -/
namespace PrimaryGroupProfile
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

abbrev liftDomain (f : A →+ B) (p t : ℕ) : AddSubgroup A :=
  f.ker.comap (scalarHom (p^t))

abbrev torsionAt (p t : ℕ) (B : Type*) [AddCommGroup B] : AddSubgroup B :=
  (scalarHom (A := B) (p^t)).ker

def projection (f : A →+ B) (p t : ℕ) : liftDomain f p t →+ torsionAt p t B where
  toFun a := ⟨f a.val, by
    change p^t • f a.val = 0
    rw [← map_nsmul]
    exact a.property⟩
  map_zero' := Subtype.ext f.map_zero
  map_add' x y := Subtype.ext (f.map_add x.val y.val)

theorem projection_onto (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ) :
    Function.Surjective (projection f p t) := by
  intro b
  obtain ⟨a, ha⟩ := hf b.val
  refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
  change f (p^t • a) = 0
  rw [map_nsmul, ha]
  exact b.property

def kernelLift (f : A →+ B) (p t : ℕ) :
    liftDomain f p t →+ (imageMap f p t).ker where
  toFun a := ⟨⟨p^t • a.val,(mem_imageAt p t _).mpr ⟨a.val,rfl⟩⟩,Subtype.ext a.property⟩
  map_zero' := Subtype.ext (Subtype.ext (nsmul_zero _))
  map_add' _ _ := Subtype.ext (Subtype.ext (nsmul_add _ _ _))

theorem kernelLift_onto (f : A →+ B) (p t : ℕ) :
    Function.Surjective (kernelLift f p t) := by
  intro x
  obtain ⟨a, ha⟩ := (mem_imageAt p t _).mp x.val.property
  refine ⟨⟨a, ?_⟩, Subtype.ext (Subtype.ext ha)⟩
  change f (p^t • a) = 0
  rw [ha]
  exact congrArg (fun z : imageAt p t B => z.val) (show imageMap f p t x.val = 0 from x.property)

def intoKernel (f : A →+ B) (p t : ℕ) : (imageMap f p t).ker →+ f.ker where
  toFun x := ⟨x.val.val, congrArg (fun z : imageAt p t B => z.val) (show imageMap f p t x.val = 0 from x.property)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def intoQuot (f : A →+ B) (p t : ℕ) :
    (imageMap f p t).ker →+ f.ker ⧸ imageAt p t f.ker :=
  (QuotientAddGroup.mk' (imageAt p t f.ker)).comp (intoKernel f p t)

theorem intoQuot_ker (f : A →+ B) (p t : ℕ) :
    (intoQuot f p t).ker = (origin f p t).range := by
  ext x
  change ((intoKernel f p t x : f.ker) : f.ker ⧸ imageAt p t f.ker) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · intro hx
    exact ⟨⟨intoKernel f p t x,hx⟩,rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property

theorem descent_ok (f : A →+ B) (p t : ℕ) :
    (projection f p t).ker ≤ ((intoQuot f p t).comp (kernelLift f p t)).ker := by
  intro x hx
  change kernelLift f p t x ∈ (intoQuot f p t).ker
  rw [intoQuot_ker]
  have hzero : f x.val = 0 :=
    congrArg (fun z : torsionAt p t B => z.val) (show projection f p t x = 0 from hx)
  let y : f.ker := ⟨x.val,hzero⟩
  exact ⟨⟨p^t • y,(mem_imageAt p t _).mpr ⟨y,rfl⟩⟩,rfl⟩

noncomputable def connecting (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ) :
    torsionAt p t B →+ f.ker ⧸ imageAt p t f.ker :=
  (projection f p t).liftOfSurjective (projection_onto f hf p t)
    ⟨(intoQuot f p t).comp (kernelLift f p t), descent_ok f p t⟩

theorem connecting_on_lift (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ)
    (a : liftDomain f p t) :
    connecting f hf p t (projection f p t a) = intoQuot f p t (kernelLift f p t a) := by
  apply AddMonoidHom.liftOfRightInverse_comp_apply

theorem connecting_range (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ) :
    (connecting f hf p t).range = (intoQuot f p t).range := by
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := projection_onto f hf p t b
    exact ⟨kernelLift f p t a,(connecting_on_lift f hf p t a).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := kernelLift_onto f p t x
    exact ⟨projection f p t a,connecting_on_lift f hf p t a⟩

theorem connecting_image_card (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ) :
    Nat.card (connecting f hf p t).range = defect f p t := by
  rw [connecting_range, ← AddSubgroup.index_ker, intoQuot_ker]
  rfl

theorem exact_connecting_balance [Finite A] [Finite B]
    (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ) :
    Nat.card (layer p t A) * Nat.card (connecting f hf p (t+1)).range =
      Nat.card (layer p t f.ker) * Nat.card (layer p t B) * Nat.card (connecting f hf p t).range := by
  rw [connecting_image_card, connecting_image_card]
  exact exact_layer_defect f hf p t

#print axioms PrimaryGroupProfile.connecting_on_lift
#print axioms PrimaryGroupProfile.connecting_image_card
#print axioms PrimaryGroupProfile.exact_connecting_balance
end PrimaryGroupProfile
