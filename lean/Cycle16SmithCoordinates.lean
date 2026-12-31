import Cycle15SmithGram

/-! Cycle 16: the actual quotient by the image of an integer matrix.
A supplied integral diagonalization (not its existence) now determines both
the probes and the representatives used by the Gram/Smith transfer. Zero
diagonal entries are allowed, and the resulting classes land in torsion. -/
namespace Cycle16.SmithCoordinates
open Cycle15.SmithPower Cycle15.SmithGram

/-- Relation presenting coker H on actual integral column vectors. -/
def imageSetoid (H : ZMap ι κ) : Setoid (V κ) where
  r x y := ∃ w, vsub x y = H.act w
  iseqv := {
    refl := by
      intro x; refine ⟨vzero, ?_⟩; rw [H.zero_act]
      funext i; simp [vsub,vzero]
    symm := by
      rintro x y ⟨w, hw⟩; refine ⟨vscale (-1) w, ?_⟩
      rw [H.scale, ← hw]; funext i; dsimp [vscale,vsub]; omega
    trans := by
      rintro x y z ⟨u,hu⟩ ⟨v,hv⟩; refine ⟨vadd u v, ?_⟩
      rw [H.add, ← hu, ← hv]; funext i; dsimp [vsub,vadd]; omega
  }

def Coker (H : ZMap ι κ) := Quotient (imageSetoid H)
def cls (H : ZMap ι κ) (x : V κ) : Coker H := Quotient.mk (imageSetoid H) x

theorem cls_eq (H : ZMap ι κ) (x y : V κ) :
    cls H x = cls H y ↔ ∃ w, vsub x y = H.act w :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Torsion as the classes having an integral representative killed modulo im H
by some positive natural integer. This definition does not assume coker H finite. -/
def Torsion (H : ZMap ι κ) := {q : Coker H // ∃ y : V κ, q = cls H y ∧
  ∃ e : Nat, 0 < e ∧ ∃ w, vscale (e : Int) y = H.act w}

def diagonal (s : Fin n → Nat) (x : V (Fin n)) : V (Fin n) :=
  fun i => (s i : Int) * x i

/-- Certificate U C = diag(s) V, where U and V are integral changes of basis.
No divisibility chain is necessary for the transfer. -/
structure DiagonalCert (C : ZMap (Fin n) (Fin n)) where
  s : Fin n → Nat
  U : ZMap (Fin n) (Fin n)
  Uinv : ZMap (Fin n) (Fin n)
  Vmap : ZMap (Fin n) (Fin n)
  Vinv : ZMap (Fin n) (Fin n)
  Ul : ∀ x, Uinv.act (U.act x) = x
  Ur : ∀ x, U.act (Uinv.act x) = x
  Vr : ∀ x, Vmap.act (Vinv.act x) = x
  Vl : ∀ x, Vinv.act (Vmap.act x) = x
  eqn : ∀ x, U.act (C.act x) = diagonal s (Vmap.act x)

variable {n : Nat} {C : ZMap (Fin n) (Fin n)} {D : Nat}

abbrev Slots (s : Fin n → Nat) := {i // 0 < s i}
abbrev Box (s : Fin n → Nat) (D : Nat) :=
  (i : Slots s) → Fin (s i.val / (s i.val).gcd D)

def probe (S : DiagonalCert C) : ZMap (Fin n) (Slots S.s) where
  act x i := S.U.act x i.val
  add x y := by funext i; exact congrFun (S.U.add x y) i.val
  scale c x := by funext i; exact congrFun (S.U.scale c x) i.val

theorem probe_image (S : DiagonalCert C) (w : V (Fin n)) (i : Slots S.s) :
    (S.s i.val : Int) ∣ (probe S).act (C.act w) i := by
  exact ⟨S.Vmap.act w i.val, congrFun (S.eqn w) i.val⟩

def packed (s : Fin n → Nat) (x : Box s D) : V (Fin n) :=
  fun i => if h : 0 < s i then ((x ⟨i,h⟩).val : Int) else 0
def liftBox (S : DiagonalCert C) {D : Nat} (x : Box S.s D) := S.Uinv.act (packed S.s x)

theorem probe_lift (S : DiagonalCert C) (x : Box S.s D) (i : Slots S.s) :
    (probe S).act (liftBox S x) i = ((x i).val : Int) := by
  change S.U.act (S.Uinv.act _) i.val = _
  rw [S.Ur]; simp [packed,i.property]

private def common (s : Fin n → Nat) (l : List (Fin n)) : Nat :=
  match l with
  | [] => 1
  | i :: t => max 1 (s i) * common s t

private theorem common_pos (s : Fin n → Nat) (l : List (Fin n)) : 0 < common s l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons i t ih =>
    exact Nat.mul_pos (by omega : 0 < max 1 (s i)) ih

private theorem divides_common (s : Fin n → Nat) (l : List (Fin n)) {i : Fin n}
    (h : i ∈ l) (hi : 0 < s i) : s i ∣ common s l := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rcases List.mem_cons.mp h with rfl | hr
    · change s _ ∣ max 1 (s _) * common s l
      rw [Nat.max_eq_right (by omega)]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih hr) (Nat.dvd_mul_left _ _)

/-- Every packed representative is torsion before and after applying M,
also if s has zero entries (the corresponding coordinates are set to zero). -/
theorem lift_killed (S : DiagonalCert C) (x : Box S.s D) :
    ∃ e : Nat, 0 < e ∧ ∃ w, vscale (e : Int) (liftBox S x) = C.act w := by
  let e := common S.s (List.finRange n)
  have hco (i : Fin n) (hi : 0 < S.s i) : S.s i ∣ e :=
    divides_common _ _ (List.mem_finRange i) hi
  let b : V (Fin n) := fun i => ((e / S.s i : Nat) : Int) * packed S.s x i
  refine ⟨e, common_pos _ _, S.Vinv.act b, ?_⟩
  have hz : S.U.act (vscale (e : Int) (liftBox S x)) = S.U.act (C.act (S.Vinv.act b)) := by
    rw [S.U.scale, S.eqn, S.Vr]
    change vscale (e : Int) (S.U.act (S.Uinv.act (packed S.s x))) = _
    rw [S.Ur]; funext i
    change (e : Int) * packed S.s x i =
      (S.s i : Int) * (((e / S.s i : Nat) : Int) * packed S.s x i)
    by_cases hi : 0 < S.s i
    · rw [← Int.mul_assoc, ← Int.natCast_mul, Nat.mul_div_cancel' (hco i hi)]
    · simp [packed,hi]
  simpa only [S.Ul] using congrArg S.Uinv.act hz

abbrev targetMap (B : Fin n → Fin n → Int) (d : Int) (p : Nat) :=
  compose (gramPower B p) (shift (matrixMap B) d)

/-- Map into the actual torsion of coker(Aᵀ A^(p+1) (A+dI)). -/
def markedClass (B : Fin n → Fin n → Int) (d : Int) (p : Nat)
    (S : DiagonalCert (shift (matrixMap B) d)) (x : Box S.s (d.natAbs^(p+1))) :
    Torsion (targetMap B d p) := by
  let y := (gramPower B p).act (liftBox S x)
  refine ⟨cls _ y, y, rfl, ?_⟩
  obtain ⟨e,he,w,hw⟩ := lift_killed S x
  refine ⟨e,he,w,?_⟩
  change vscale _ ((gramPower B p).act (liftBox S x)) = (gramPower B p).act _
  rw [← (gramPower B p).scale, hw]

/-- Smith-coordinate lower bound as an actual injection into target torsion.
All probe, lift, and collision hypotheses of Cycle15 are now discharged. -/
theorem markedClass_injective (B : Fin n → Fin n → Int) (d : Int) (p : Nat)
    (S : DiagonalCert (shift (matrixMap B) d)) :
    ∀ x y, markedClass B d p S x = markedClass B d p S y → x = y := by
  apply matrix_smith_transfer B d p (fun i : Slots S.s => S.s i.val)
    (fun i => i.property) (probe S) (probe_image S) (liftBox S) (probe_lift S)
  intro x y h
  have hq := congrArg Subtype.val h
  change cls (targetMap B d p) _ = cls _ _ at hq
  obtain ⟨w,hw⟩ := (cls_eq _ _ _).mp hq
  refine ⟨w, ?_⟩
  rw [(gramPower B p).sub_act]; exact hw

/-- Equality in a concrete matrix cokernel under an integral diagonalization.
In particular, at s_i=0 the divisibility condition means literal equality. -/
theorem cls_eq_iff_divides (S : DiagonalCert C) (x y : V (Fin n)) :
    cls C x = cls C y ↔ ∀ i, (S.s i : Int) ∣ S.U.act x i - S.U.act y i := by
  constructor
  · intro h i
    obtain ⟨w,hw⟩ := (cls_eq _ _ _).mp h
    have hu := congrArg S.U.act hw
    rw [S.U.sub_act, S.eqn] at hu
    exact ⟨S.Vmap.act w i, congrFun hu i⟩
  · intro h
    let b : V (Fin n) := fun i => (S.U.act x i - S.U.act y i) / (S.s i : Int)
    apply (cls_eq _ _ _).mpr
    refine ⟨S.Vinv.act b, ?_⟩
    have hu : S.U.act (vsub x y) = S.U.act (C.act (S.Vinv.act b)) := by
      rw [S.U.sub_act,S.eqn,S.Vr]; funext i
      exact (Int.mul_ediv_cancel_of_dvd (h i)).symm
    simpa only [S.Ul] using congrArg S.Uinv.act hu

abbrev Digits (s : Fin n → Nat) := (i : Slots s) → Fin (s i.val)

def remDigit (a : Int) (m : Nat) (hm : 0 < m) : Fin m :=
  ⟨(a % (m : Int)).toNat, (Int.toNat_lt' hm).mpr (Int.emod_lt_of_pos _ (by omega))⟩

theorem remDigit_value (a : Int) (m : Nat) (hm : 0 < m) :
    ((remDigit a m hm).val : Int) = a % (m : Int) := by
  have hn := Int.emod_nonneg a (b := (m : Int)) (by omega)
  change (((a % (m : Int)).toNat : Nat) : Int) = _
  omega

def readDigits (S : DiagonalCert C) (q : Coker C) : Digits S.s :=
  Quotient.lift (s := imageSetoid C)
    (fun x i => remDigit (S.U.act x i.val) (S.s i.val) i.property)
    (by
      intro x y h; funext i
      have hd := (cls_eq_iff_divides S x y).mp ((cls_eq C x y).mpr h) i.val
      have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
      exact Fin.ext (congrArg Int.toNat hm)) q

private theorem killed_free_zero (S : DiagonalCert C) (y : V (Fin n))
    (h : ∃ e : Nat, 0 < e ∧ ∃ w, vscale (e : Int) y = C.act w) (i : Fin n)
    (hi : S.s i = 0) : S.U.act y i = 0 := by
  obtain ⟨e,he,w,hw⟩ := h
  have hu := congrArg S.U.act hw
  rw [S.U.scale,S.eqn] at hu
  have heq := congrFun hu i
  change (e : Int) * S.U.act y i = (S.s i : Int) * S.Vmap.act w i at heq
  simp [hi] at heq
  exact (Int.mul_eq_zero.mp heq).resolve_left (by omega)

theorem torsion_read_injective (S : DiagonalCert C) :
    ∀ a b : Torsion C, readDigits S a.val = readDigits S b.val → a = b := by
  rintro ⟨a,x,rfl,hx⟩ ⟨b,y,rfl,hy⟩ he
  apply Subtype.ext
  apply (cls_eq_iff_divides S x y).mpr
  intro i
  by_cases hi : 0 < S.s i
  · have hr := congrFun he ⟨i,hi⟩
    change remDigit (S.U.act x i) (S.s i) hi = remDigit (S.U.act y i) (S.s i) hi at hr
    have hv := congrArg (fun z : Fin (S.s i) => (z.val : Int)) hr
    rw [remDigit_value,remDigit_value] at hv
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hv)
  · have hz : S.s i = 0 := by omega
    rw [killed_free_zero S x hx i hz,killed_free_zero S y hy i hz]
    simp

/-- Conversely every combination of positive diagonal residues is an actual
torsion class. This also handles the empty grid (all diagonal entries zero). -/
theorem torsion_read_surjective (S : DiagonalCert C) (x : Digits S.s) :
    ∃ a : Torsion C, readDigits S a.val = x := by
  let z : Box S.s 1 := fun i => ⟨(x i).val, by simp⟩
  let v := liftBox S z
  refine ⟨⟨cls C v,v,rfl,lift_killed S z⟩,?_⟩
  funext i
  change remDigit (S.U.act v i.val) (S.s i.val) i.property = x i
  have hv : S.U.act v i.val = ((x i).val : Int) := probe_lift S z i
  apply Fin.ext
  rw [hv]
  change (((x i).val : Int) % (S.s i.val : Int)).toNat = (x i).val
  rw [Int.emod_eq_of_lt (by omega) (by exact Int.ofNat_lt.mpr (x i).isLt)]
  simp

/-- Concrete finite-to-finite injection: a second integral diagonalization
now encodes the target by exactly its positive cyclic orders, without assuming
a separately supplied index or cardinality bound. -/
theorem finite_digits_injective (B : Fin n → Fin n → Int) (d : Int) (p : Nat)
    (S : DiagonalCert (shift (matrixMap B) d)) (T : DiagonalCert (targetMap B d p)) :
    ∀ x y : Box S.s (d.natAbs^(p+1)),
      readDigits T (markedClass B d p S x).val = readDigits T (markedClass B d p S y).val → x = y := by
  intro x y h
  exact markedClass_injective B d p S x y (torsion_read_injective T _ _ h)

#print axioms cls_eq_iff_divides
#print axioms remDigit_value
#print axioms torsion_read_injective
#print axioms torsion_read_surjective
#print axioms finite_digits_injective

#print axioms cls_eq
#print axioms probe_image
#print axioms probe_lift
#print axioms lift_killed
#print axioms markedClass_injective
end Cycle16.SmithCoordinates
