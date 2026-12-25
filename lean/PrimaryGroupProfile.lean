import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite

/-! For an additive abelian group, the order of the p-torsion of the t-th
power image is the successive image ratio. An embedding induces an embedding
of these torsion layers. We do not require p prime (or the group p-primary).
Indexing: for a finite abelian p-group the layer indexed by t counts cyclic
summands of exponent >= t+1 logarithmically; a Smith decomposition itself is
not asserted by the theorems below. -/
namespace PrimaryGroupProfile

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def scalarHom (n : ℕ) : A →+ A where
  toFun x := n • x
  map_zero' := nsmul_zero _
  map_add' _ _ := nsmul_add _ _ _

def imageAt (p t : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (scalarHom (A := A) (p ^ t)).range

theorem mem_imageAt (p t : ℕ) (x : A) :
    x ∈ imageAt p t A ↔ ∃ a : A, p ^ t • a = x := Iff.rfl

theorem next_smul (p t : ℕ) (a : A) :
    p ^ (t+1) • a = p • (p^t • a) := by rw [pow_succ, mul_nsmul]

def step (p t : ℕ) : imageAt p t A →+ imageAt p (t+1) A where
  toFun y := ⟨p • y.val, by
    obtain ⟨a, ha⟩ := (mem_imageAt p t y.val).mp y.property
    exact (mem_imageAt p (t+1) _).mpr ⟨a, by rw [next_smul, ha]⟩⟩
  map_zero' := Subtype.ext (nsmul_zero _)
  map_add' x y := Subtype.ext (nsmul_add _ _ _)

theorem step_surjective (p t : ℕ) : Function.Surjective (step (A := A) p t) := by
  intro y
  obtain ⟨a, ha⟩ := (mem_imageAt p (t+1) y.val).mp y.property
  refine ⟨⟨p^t • a, (mem_imageAt p t _).mpr ⟨a,rfl⟩⟩, Subtype.ext ?_⟩
  exact (next_smul p t a).symm.trans ha

abbrev layer (p t : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup (imageAt p t A) :=
  (step (A := A) p t).ker

theorem mem_layer (p t : ℕ) (x : imageAt p t A) :
    x ∈ layer p t A ↔ p • x.val = 0 := by
  change step p t x = 0 ↔ _
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem layer_card_times_next (p t : ℕ) :
    Nat.card (layer p t A) * Nat.card (imageAt p (t+1) A) = Nat.card (imageAt p t A) :=
  AddSubgroup.card_ker_mul_card_of_surjective (step_surjective (A := A) p t)

def layerMap (f : A →+ B) (p t : ℕ) (x : layer p t A) : layer p t B := by
  let y : imageAt p t B := ⟨f x.val.val, by
    obtain ⟨a, ha⟩ := (mem_imageAt p t _).mp x.val.property
    exact (mem_imageAt p t _).mpr ⟨f a, by rw [← map_nsmul, ha]⟩⟩
  refine ⟨y, (mem_layer p t y).mpr ?_⟩
  change p • f x.val.val = 0
  rw [← map_nsmul, (mem_layer p t x.val).mp x.property, map_zero]

theorem layerMap_injective (f : A →+ B) (hf : Function.Injective f) (p t : ℕ) :
    Function.Injective (layerMap f p t) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (hf (congrArg (fun z : layer p t B => z.val.val) h)))

theorem layer_card_mono [Finite B] (f : A →+ B) (hf : Function.Injective f) (p t : ℕ) :
    Nat.card (layer p t A) ≤ Nat.card (layer p t B) :=
  Nat.card_le_card_of_injective _ (layerMap_injective f hf p t)

theorem subgroup_layer_card_le [Finite A] (K : AddSubgroup A) (p t : ℕ) :
    Nat.card (layer p t K) ≤ Nat.card (layer p t A) :=
  layer_card_mono K.subtype (fun _ _ h => Subtype.ext h) p t

theorem image_ratio [Finite A] (p t : ℕ) :
    Nat.card (imageAt p t A) / Nat.card (imageAt p (t+1) A) = Nat.card (layer p t A) := by
  rw [← layer_card_times_next (A := A) p t, Nat.mul_div_cancel _ Nat.card_pos]

theorem subgroup_image_ratio_le [Finite A] (K : AddSubgroup A) (p t : ℕ) :
    Nat.card (imageAt p t K) / Nat.card (imageAt p (t+1) K) ≤
    Nat.card (imageAt p t A) / Nat.card (imageAt p (t+1) A) := by
  rw [image_ratio, image_ratio]
  exact subgroup_layer_card_le K p t

#print axioms PrimaryGroupProfile.subgroup_image_ratio_le
#print axioms PrimaryGroupProfile.layer_card_times_next
#print axioms PrimaryGroupProfile.subgroup_layer_card_le

def imageMap (f : A →+ B) (p t : ℕ) : imageAt p t A →+ imageAt p t B where
  toFun x := ⟨f x.val, by
    obtain ⟨a, ha⟩ := (mem_imageAt p t _).mp x.property
    exact (mem_imageAt p t _).mpr ⟨f a, by rw [← map_nsmul, ha]⟩⟩
  map_zero' := Subtype.ext f.map_zero
  map_add' x y := Subtype.ext (f.map_add x.val y.val)

theorem imageMap_onto (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ) :
    Function.Surjective (imageMap f p t) := by
  intro y
  obtain ⟨b, hb⟩ := (mem_imageAt p t y.val).mp y.property
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨⟨p^t • a, (mem_imageAt p t _).mpr ⟨a,rfl⟩⟩, Subtype.ext ?_⟩
  exact (map_nsmul f (p^t) a).trans hb

theorem quotient_layer_balance [Finite A] [Finite B]
    (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ) :
    Nat.card (layer p t A) * Nat.card (imageMap f p (t+1)).ker =
      Nat.card (imageMap f p t).ker * Nat.card (layer p t B) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := imageAt p (t+1) B))
  rw [Nat.mul_assoc, Nat.mul_assoc,
      AddSubgroup.card_ker_mul_card_of_surjective (imageMap_onto f hf p (t+1)),
      layer_card_times_next, layer_card_times_next,
      AddSubgroup.card_ker_mul_card_of_surjective (imageMap_onto f hf p t)]

theorem imageAt_succ_le (p t : ℕ) : imageAt p (t+1) A ≤ imageAt p t A := by
  intro y hy
  obtain ⟨a, rfl⟩ := (mem_imageAt p (t+1) y).mp hy
  exact (mem_imageAt p t _).mpr ⟨p • a, by rw [pow_succ', mul_nsmul]⟩

def kerIncl (f : A →+ B) (p t : ℕ)
    (x : (imageMap f p (t+1)).ker) : (imageMap f p t).ker := by
  let y : imageAt p t A := ⟨x.val.val, imageAt_succ_le p t x.val.property⟩
  refine ⟨y, ?_⟩
  have hx : imageMap f p (t+1) x.val = 0 := x.property
  exact Subtype.ext (congrArg (fun z : imageAt p (t+1) B => z.val) hx)

theorem kerIncl_injective (f : A →+ B) (p t : ℕ) :
    Function.Injective (kerIncl f p t) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : (imageMap f p t).ker => z.val.val) h))

theorem quotient_layer_card_le [Finite A] [Finite B]
    (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ) :
    Nat.card (layer p t B) ≤ Nat.card (layer p t A) := by
  have hinc := Nat.card_le_card_of_injective _ (kerIncl_injective f p t)
  apply Nat.le_of_mul_le_mul_right (c := Nat.card (imageMap f p (t+1)).ker)
  calc
    _ ≤ Nat.card (layer p t B) * Nat.card (imageMap f p t).ker :=
      Nat.mul_le_mul_left _ hinc
    _ = _ := (Nat.mul_comm ..).trans (quotient_layer_balance f hf p t).symm
  exact Nat.card_pos

#print axioms PrimaryGroupProfile.quotient_layer_balance
#print axioms PrimaryGroupProfile.quotient_layer_card_le

/-- Inclusion of p^t(ker f) into ker(f|p^t A). These subgroups need not agree. -/
def origin (f : A →+ B) (p t : ℕ) : imageAt p t f.ker →+ (imageMap f p t).ker where
  toFun x := ⟨imageMap f.ker.subtype p t x, Subtype.ext x.val.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem origin_injective (f : A →+ B) (p t : ℕ) : Function.Injective (origin f p t) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun z : (imageMap f p t).ker => z.val.val) h))

/-- Index of p^t(ker f) in ker(f|p^t A), the multiplicative connecting defect. -/
noncomputable def defect (f : A →+ B) (p t : ℕ) : ℕ := (origin f p t).range.index

theorem kernel_factor (f : A →+ B) (p t : ℕ) :
    Nat.card (imageAt p t f.ker) * defect f p t = Nat.card (imageMap f p t).ker := by
  have hc : Nat.card (imageAt p t f.ker) = Nat.card (origin f p t).range :=
    Nat.card_congr (Equiv.ofInjective _ (origin_injective f p t))
  rw [hc]
  exact AddSubgroup.card_mul_index _

theorem exact_layer_defect [Finite A] [Finite B]
    (f : A →+ B) (hf : Function.Surjective f) (p t : ℕ) :
    Nat.card (layer p t A) * defect f p (t+1) =
      Nat.card (layer p t f.ker) * Nat.card (layer p t B) * defect f p t := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := imageAt p (t+1) f.ker))
  calc
    _ = Nat.card (layer p t A) * (Nat.card (imageAt p (t+1) f.ker) * defect f p (t+1)) := by ac_rfl
    _ = _ := congrArg (fun n => Nat.card (layer p t A) * n) (kernel_factor f p (t+1))
    _ = _ := quotient_layer_balance f hf p t
    _ = (Nat.card (imageAt p t f.ker) * defect f p t) * Nat.card (layer p t B) := by rw [kernel_factor]
    _ = _ := by rw [← layer_card_times_next (A := f.ker) p t]; ac_rfl

#print axioms PrimaryGroupProfile.exact_layer_defect

end PrimaryGroupProfile
