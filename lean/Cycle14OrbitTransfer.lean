import Std

/-! Move a one-slot representative around a permutation orbit. We only require
injectivity of the chosen reindexing and forward invariance of the two forms. -/
namespace Cycle14.OrbitTransfer
universe u v w
variable {I : Type u} {X : Type v} {W : Sort w} [DecidableEq I]

/-- Apply an endomorphism to exactly one argument of an input tuple. -/
def atSlot (i : I) (f : X → X) (v : I → X) (j : I) : X :=
  if j = i then f (v j) else v j

def pull (rho : I → I) (v : I → X) (j : I) : X := v (rho j)

def orbitAt (rho : I → I) (i : I) : Nat → I
  | 0 => i
  | n + 1 => rho (orbitAt rho i n)

theorem pull_at_image
    (rho : I → I) (hinj : ∀ ⦃i j⦄, rho i = rho j → i = j)
    (i : I) (f : X → X) (v : I → X) :
    atSlot i f (pull rho v) = pull rho (atSlot (rho i) f v) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [atSlot, pull]
  · have h' : rho j ≠ rho i := fun e => h (hinj e)
    simp [atSlot, pull, h, h']

/-- If V is represented inside invariant U at slot i, transporting the tuple
does not change V either. The identical operator represents V at every forward
orbit slot. Both invariance hypotheses matter; no symmetry of all modes is assumed. -/
theorem representation_along_orbit
    (rho : I → I) (hinj : ∀ ⦃i j⦄, rho i = rho j → i = j)
    (U V : (I → X) → W) (f : X → X) (i : I)
    (hU : ∀ v, U (pull rho v) = U v) (hV : ∀ v, V (pull rho v) = V v)
    (h0 : ∀ v, V v = U (atSlot i f v)) :
    ∀ n v, V v = U (atSlot (orbitAt rho i n) f v) := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro v
    calc
      V v = V (pull rho v) := (hV v).symm
      _ = U (atSlot (orbitAt rho i n) f (pull rho v)) := ih (pull rho v)
      _ = U (pull rho (atSlot (rho (orbitAt rho i n)) f v)) :=
        congrArg U (pull_at_image rho hinj _ f v)
      _ = U (atSlot (orbitAt rho i (n+1)) f v) := hU _

/-- Transfer identity at any two slots in the distinguished orbit. -/
theorem transfer_between_orbit_slots
    (rho : I → I) (hinj : ∀ ⦃i j⦄, rho i = rho j → i = j)
    (U V : (I → X) → W) (f : X → X) (i : I)
    (hU : ∀ v, U (pull rho v) = U v) (hV : ∀ v, V (pull rho v) = V v)
    (h0 : ∀ v, V v = U (atSlot i f v)) (m n : Nat) (v : I → X) :
    U (atSlot (orbitAt rho i m) f v) = U (atSlot (orbitAt rho i n) f v) := by
  have h := representation_along_orbit rho hinj U V f i hU hV h0
  exact (h m v).symm.trans (h n v)

#print axioms pull_at_image
#print axioms representation_along_orbit
#print axioms transfer_between_orbit_slots


theorem atSlot_comp (i : I) (f g : X → X) (v : I → X) :
    atSlot i f (atSlot i g v) = atSlot i (fun a => f (g a)) v := by
  funext j
  by_cases h : j = i <;> simp [atSlot, h]

theorem atSlot_disjoint (i j : I) (hij : i ≠ j) (f g : X → X) (v : I → X) :
    atSlot i f (atSlot j g v) = atSlot j g (atSlot i f v) := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [atSlot, hij]
  · by_cases hj : k = j <;> simp [atSlot, hi, hj, Ne.symm hij]

/-- Transfers to two distinct auxiliary slots suffice on any tuple of arguments. -/
theorem commute_observed_at_slots (U : (I → X) → W) (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f g : X → X)
    (hf : ∀ v, U (atSlot i f v) = U (atSlot j f v))
    (hg : ∀ v, U (atSlot i g v) = U (atSlot k g v))
    (v : I → X) :
    U (atSlot i f (atSlot i g v)) = U (atSlot i g (atSlot i f v)) := by
  calc
    U (atSlot i f (atSlot i g v)) = U (atSlot j f (atSlot i g v)) := hf _
    _ = U (atSlot i g (atSlot j f v)) := congrArg U (atSlot_disjoint j i (Ne.symm hij) f g v)
    _ = U (atSlot k g (atSlot j f v)) := hg _
    _ = U (atSlot j f (atSlot k g v)) := congrArg U (atSlot_disjoint k j (Ne.symm hjk) g f v)
    _ = U (atSlot i f (atSlot k g v)) := (hf _).symm
    _ = U (atSlot k g (atSlot i f v)) := congrArg U (atSlot_disjoint i k hik f g v)
    _ = U (atSlot i g (atSlot i f v)) := (hg _).symm

/-- One orbit with three distinct slots forces commuting operators. The proof uses the
invariance of the shared base form and the two represented forms separately, and
first-slot point separation, not full permutation symmetry or multilinearity. -/
theorem commute_of_three_orbit_slots
    (rho : I → I) (hinj : ∀ ⦃i j⦄, rho i = rho j → i = j)
    (U Vf Vg : (I → X) → W) (f g : X → X) (i : I) (m n : Nat)
    (hij : i ≠ orbitAt rho i m) (hik : i ≠ orbitAt rho i n)
    (hjk : orbitAt rho i m ≠ orbitAt rho i n)
    (hU : ∀ v, U (pull rho v) = U v)
    (hVf : ∀ v, Vf (pull rho v) = Vf v) (hVg : ∀ v, Vg (pull rho v) = Vg v)
    (h0f : ∀ v, Vf v = U (atSlot i f v)) (h0g : ∀ v, Vg v = U (atSlot i g v))
    (separates : ∀ ⦃a b : X⦄,
      (∀ v, U (atSlot i (fun _ => a) v) = U (atSlot i (fun _ => b) v)) → a = b)
    (x : X) : f (g x) = g (f x) := by
  have hf := transfer_between_orbit_slots rho hinj U Vf f i hU hVf h0f 0 m
  have hg := transfer_between_orbit_slots rho hinj U Vg g i hU hVg h0g 0 n
  apply separates
  intro v
  have h := commute_observed_at_slots U i (orbitAt rho i m) (orbitAt rho i n)
    hij hik hjk f g hf hg (atSlot i (fun _ => x) v)
  simpa only [atSlot_comp] using h

#print axioms atSlot_comp
#print axioms atSlot_disjoint
#print axioms commute_observed_at_slots
#print axioms commute_of_three_orbit_slots

end Cycle14.OrbitTransfer
