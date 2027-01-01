import Std

/-!
Two four-dimensional monodromies in bases with their kernels aligned.
For the nilpotent parts N13 and N22 the chains are respectively
(1), (4 -> 3 -> 2) and (3 -> 1), (4 -> 2). The diagonal shift is l.
Only the elementary scalar laws used in the proof are required.
The calculation works over any field, including characteristic two.
No geometric or cohomological identification is part of this file.
-/

namespace Blocks

structure Scalars (K : Type) where
  z : K
  add : K → K → K
  mul : K → K → K
  sub : K → K → K
  addCancel : ∀ a b c, add a b = add a c → b = c
  mulZero : ∀ a, mul a z = z
  zeroMul : ∀ a, mul z a = z
  regular : ∀ a b, a ≠ z → mul a b = z → b = z
  subZero : ∀ a b, sub a b = z ↔ a = b
  move : ∀ l u x y, add (mul l x) y = mul u x ↔ y = mul (sub u l) x

structure V (K : Type) where
  a : K
  b : K
  c : K
  d : K

variable {K : Type} (s : Scalars K)

def O : V K := ⟨s.z, s.z, s.z, s.z⟩

def plus (x y : V K) : V K :=
  ⟨s.add x.a y.a, s.add x.b y.b, s.add x.c y.c, s.add x.d y.d⟩

def sm (u : K) (x : V K) : V K :=
  ⟨s.mul u x.a, s.mul u x.b, s.mul u x.c, s.mul u x.d⟩

def N13 (x : V K) : V K := ⟨s.z, x.c, x.d, s.z⟩
def N22 (x : V K) : V K := ⟨x.c, x.d, s.z, s.z⟩

def J (N : V K → V K) (l : K) (x : V K) : V K :=
  plus s (sm s l x) (N x)

theorem plusCancel (x y w : V K) (h : plus s x y = plus s x w) : y = w := by
  obtain ⟨a,b,c,d⟩ := y
  obtain ⟨p,q,r,t⟩ := w
  have ha : a = p := s.addCancel x.a a p (congrArg V.a h)
  have hb : b = q := s.addCancel x.b b q (congrArg V.b h)
  have hc : c = r := s.addCancel x.c c r (congrArg V.c h)
  have hd : d = t := s.addCancel x.d d t (congrArg V.d h)
  rw [ha, hb, hc, hd]

theorem shift (N : V K → V K) (l u : K) (x : V K) :
    J s N l x = sm s u x ↔ N x = sm s (s.sub u l) x := by
  unfold J plus sm
  generalize N x = y
  cases y
  simp only [V.mk.injEq, s.move]

theorem nil13 (x : V K) : N13 s (N13 s (N13 s x)) = O s := rfl

theorem nil22 (x : V K) : N22 s (N22 s x) = O s := rfl

theorem square13 (x : V K) :
    N13 s (N13 s x) = O s ↔ x.d = s.z := by
  simp [N13, O]

theorem kernel13 (x : V K) :
    N13 s x = O s ↔ x.c = s.z ∧ x.d = s.z := by
  simp [N13, O]

theorem kernel22 (x : V K) :
    N22 s x = O s ↔ x.c = s.z ∧ x.d = s.z := by
  simp [N22, O]

theorem scalarZero (x : V K) : sm s s.z x = O s := by
  simp [sm, O, s.zeroMul]

theorem zeroVector (a : K) : sm s a (O s) = O s := by
  simp [sm, O, s.mulZero]

theorem off13 (a : K) (ha : a ≠ s.z) (x : V K) :
    N13 s x = sm s a x ↔ x = O s := by
  constructor
  · intro h
    have hd := s.regular a x.d ha (Eq.symm (congrArg V.d h))
    have hc := s.regular a x.c ha (Eq.trans (Eq.symm (congrArg V.c h)) hd)
    have hb := s.regular a x.b ha (Eq.trans (Eq.symm (congrArg V.b h)) hc)
    have hx := s.regular a x.a ha (Eq.symm (congrArg V.a h))
    change V.mk x.a x.b x.c x.d = O s
    rw [hx, hb, hc, hd]
    rfl
  · intro h
    rw [h, zeroVector]
    rfl

theorem off22 (a : K) (ha : a ≠ s.z) (x : V K) :
    N22 s x = sm s a x ↔ x = O s := by
  constructor
  · intro h
    have hd := s.regular a x.d ha (Eq.symm (congrArg V.d h))
    have hc := s.regular a x.c ha (Eq.symm (congrArg V.c h))
    have hb := s.regular a x.b ha (Eq.trans (Eq.symm (congrArg V.b h)) hd)
    have hx := s.regular a x.a ha (Eq.trans (Eq.symm (congrArg V.a h)) hc)
    change V.mk x.a x.b x.c x.d = O s
    rw [hx, hb, hc, hd]
    rfl
  · intro h
    rw [h, zeroVector]
    rfl

theorem commonPlane (l : K) (x : V K) :
    J s (N13 s) l x = sm s l x ↔ x.c = s.z ∧ x.d = s.z := by
  rw [shift, (s.subZero l l).mpr rfl, scalarZero, kernel13]

theorem sameEigen (l u : K) (x : V K) :
    J s (N13 s) l x = sm s u x ↔ J s (N22 s) l x = sm s u x := by
  rw [shift, shift]
  by_cases h : s.sub u l = s.z
  · rw [h, scalarZero, kernel13, kernel22]
  · rw [off13 s _ h, off22 s _ h]

/-- A nonzero scalar c around the cycle has inverse u. -/
theorem sameFixed (l c u : K)
    (inv : ∀ a b, s.mul c a = b ↔ a = s.mul u b) (x : V K) :
    sm s c (J s (N13 s) l x) = x ↔ sm s c (J s (N22 s) l x) = x := by
  have cancel (y : V K) : sm s c y = x ↔ y = sm s u x := by
    cases x
    cases y
    simp only [sm, V.mk.injEq, inv]
  rw [cancel, cancel, sameEigen]

def eig (N : V K → V K) (l u : K) := {x : V K // J s N l x = sm s u x}

def forward (l u : K) (x : eig s (N13 s) l u) : eig s (N22 s) l u :=
  ⟨x.val, (sameEigen s l u x.val).mp x.property⟩

def backward (l u : K) (x : eig s (N22 s) l u) : eig s (N13 s) l u :=
  ⟨x.val, (sameEigen s l u x.val).mpr x.property⟩

theorem twoSided (l u : K) :
    (∀ x, backward s l u (forward s l u x) = x) ∧
    (∀ y, forward s l u (backward s l u y) = y) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem noInjection (l t : K) (ht : t ≠ s.z) (T : V K → V K)
    (linear : ∀ x y, T (plus s (sm s l x) y) = plus s (sm s l (T x)) (T y))
    (inter : ∀ x, T (J s (N13 s) l x) = J s (N22 s) l (T x)) :
    ¬ Function.Injective T := by
  have commute (x : V K) : T (N13 s x) = N22 s (T x) := by
    apply plusCancel s (sm s l (T x))
    rw [← linear]
    exact inter x
  have both (x : V K) : T (N13 s (N13 s x)) = O s := by
    rw [commute, commute, nil22]
  intro inj
  let v : V K := ⟨s.z,s.z,s.z,t⟩
  have h : N13 s (N13 s v) = O s := inj ((both v).trans (both (O s)).symm)
  exact ht ((square13 s v).mp h)

end Blocks

#print axioms Blocks.plusCancel
#print axioms Blocks.shift
#print axioms Blocks.nil13
#print axioms Blocks.nil22
#print axioms Blocks.square13
#print axioms Blocks.kernel13
#print axioms Blocks.kernel22
#print axioms Blocks.scalarZero
#print axioms Blocks.zeroVector
#print axioms Blocks.off13
#print axioms Blocks.off22
#print axioms Blocks.commonPlane
#print axioms Blocks.sameEigen
#print axioms Blocks.sameFixed
#print axioms Blocks.twoSided
#print axioms Blocks.noInjection
