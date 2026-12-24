import Std

/-!
Conditional incident-energy induction for rank losses beyond two.
This file separates integer arithmetic, induction, and scalar Schur
contradiction from all geometric / matrix premises.  In particular,
an application to matrix lifts must construct the explicit Premises
and EqualityPremises records below.  Merely passing these premises
is not a formalization of a theorem of Yeo.
-/
namespace YeoInduction
universe u

structure Block where
  rows : Nat
  height : Nat
  energy : Nat
  singular : Bool

/-- A nonsingular block has the published path lower bound. A regular
singular block has cost d*r, h≥1 and the nonzero-minor inequality.
All of these matrix facts are premises of the arithmetic layer. -/
def BlockValid (d t : Nat) (B : Block) : Prop :=
  (B.singular = false → t * B.height ≤ B.energy) ∧
  (B.singular = true → 1 ≤ B.height ∧ d ≤ B.rows ∧
    B.energy = d * B.rows ∧ t * (B.height-1) < B.rows-1)

/-- From the nonzero-minor inequality, using t≥3, h≥1, r≥2. -/
theorem two_mul_height_le {r h t : Nat} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (ht : 3 ≤ t) (hm : t*(h-1) < r-1) : 2*h ≤ r := by
  have ha := Nat.mul_le_mul_right (h-1) ht
  omega

/-- Strict except the small r=2 case. -/
theorem two_mul_height_lt {r h t : Nat} (hr : 3 ≤ r) (hh : 1 ≤ h)
    (ht : 3 ≤ t) (hm : t*(h-1) < r-1) : 2*h < r := by
  have ha := Nat.mul_le_mul_right (h-1) ht
  omega

theorem regular_block_lower {d t : Nat} (hd : 2 ≤ d) (ht : 2*d ≤ t)
    {B : Block} (hb : BlockValid d t B) :
    (2*d)*B.height ≤ B.energy := by
  cases h : B.singular with
  | false => exact Nat.le_trans (Nat.mul_le_mul_right B.height ht) (hb.1 h)
  | true =>
    obtain ⟨hh,hr,he,hm⟩ := hb.2 h
    have hb := two_mul_height_le (Nat.le_trans hd hr) hh (by omega : 3 ≤ t) hm
    rw [he]
    calc
      (2*d)*B.height = d*(2*B.height) := by simp [Nat.mul_comm,Nat.mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left d hb

/-- In the equality range, every block has cost at least t*h, and a
regular singular block has strictly greater cost. -/
theorem block_equality_range {d t : Nat} (hd : 2 ≤ d) (htlo : 2*d-1 ≤ t)
    (hthi : t ≤ 2*d) (hsq : t < d^2) {B : Block} (hb : BlockValid d t B) :
    t*B.height ≤ B.energy ∧ (B.singular = true → t*B.height < B.energy) := by
  have hs : B.singular = true → t*B.height < B.energy := by
    intro h
    obtain ⟨hh,hr,he,hm⟩ := hb.2 h
    rw [he]
    by_cases heq : t = 2*d
    · have hd3 : 3 ≤ d := by
        by_cases h : 3 ≤ d
        · exact h
        · have e : d = 2 := by omega
          subst d
          omega
      have hstrict := two_mul_height_lt (Nat.le_trans hd3 hr) hh (by omega : 3 ≤ t) hm
      rw [heq]
      calc
        (2*d)*B.height = d*(2*B.height) := by simp [Nat.mul_comm,Nat.mul_left_comm]
        _ < _ := Nat.mul_lt_mul_of_pos_left hstrict (by omega)
    · have hstrict : t < 2*d := by omega
      have hle := two_mul_height_le (Nat.le_trans hd hr) hh (by omega : 3 ≤ t) hm
      calc
        t*B.height < (2*d)*B.height := Nat.mul_lt_mul_of_pos_right hstrict (by omega)
        _ = d*(2*B.height) := by simp [Nat.mul_comm,Nat.mul_left_comm]
        _ ≤ _ := Nat.mul_le_mul_left d hle
  refine ⟨?_,hs⟩
  cases h : B.singular with
  | false => exact hb.1 h
  | true => exact Nat.le_of_lt (hs h)

def blockEnergy (L : List Block) : Nat := (L.map Block.energy).sum
def blockHeight (L : List Block) : Nat := (L.map Block.height).sum

theorem block_sum_lower (c : Nat) (L : List Block)
    (h : ∀ B ∈ L, c*B.height ≤ B.energy) : c*blockHeight L ≤ blockEnergy L := by
  induction L with
  | nil => simp [blockHeight,blockEnergy]
  | cons B L ih =>
    have hB := h B (by simp)
    have hL := ih (fun D hD => h D (by simp [hD]))
    simp only [blockHeight,List.map_cons,List.sum_cons,blockEnergy,Nat.mul_add] at *
    omega

theorem block_sum_strict (c : Nat) (L : List Block)
    (h : ∀ B ∈ L, c*B.height ≤ B.energy)
    (hs : ∃ B ∈ L, c*B.height < B.energy) :
    c*blockHeight L < blockEnergy L := by
  induction L with
  | nil => simp at hs
  | cons B L ih =>
    have hB := h B (by simp)
    have hL : ∀ D ∈ L, c*D.height ≤ D.energy := fun D hD => h D (by simp [hD])
    obtain ⟨D,hD,hDs⟩ := hs
    simp only [List.mem_cons] at hD
    rcases hD with hEq | hTail
    · subst D
      have hh := block_sum_lower c L hL
      simp only [blockHeight,List.map_cons,List.sum_cons,blockEnergy,Nat.mul_add] at *
      omega
    · have hh := ih hL ⟨D,hTail,hDs⟩
      simp only [blockHeight,List.map_cons,List.sum_cons,blockEnergy,Nat.mul_add] at *
      omega

/-- All dimensions live in one state type, so a deletion is a relation
between two states (possibly of different dimension). Height is intended
to be the greatest attainable lift nullity, not the actual corank of just
one chosen lift. -/
structure Model (S : Type u) where
  height : S → Nat
  energy : S → Nat
  singular : S → Prop
  incident : S → List Nat
  deletion : S → Nat → S → Prop
  stable : S → Prop

/-- Precisely stated matrix premises. No axioms or opaque imports purport
to establish them here. The block accounting permits arbitrary wrapping
lifts, using their maximal attainable deficit rather than their own support. -/
structure Premises {S : Type u} (M : Model S) (d t : Nat) : Prop where
  nonsingular_lower : ∀ x, ¬ M.singular x → t*M.height x ≤ M.energy x
  singular_incident : ∀ x, M.singular x → ∃ I ∈ M.incident x, 2*d-1 ≤ I
  delete_exists : ∀ x I, I ∈ M.incident x → ∃ y, M.deletion x I y
  delete_energy : ∀ x I y, M.deletion x I y → M.energy x = M.energy y + I
  delete_height : ∀ x I y, M.deletion x I y → M.height x ≤ M.height y + 1
  split : ∀ x, M.singular x → (∀ I ∈ M.incident x, I ≤ 2*d-1) →
    ∃ L : List Block, (∀ B ∈ L, BlockValid d t B) ∧
      M.height x ≤ blockHeight L ∧ M.energy x = blockEnergy L ∧
      (∃ B ∈ L, B.singular = true)

/-- Universal deficit lower bound, conditional on Premises.  Induct on
the requested deficit k, not on dimension or on the modulus. -/
theorem incident_induction {S : Type u} {M : Model S} {d t : Nat}
    (hd : 2 ≤ d) (P : Premises M d t) :
    ∀ k x, k ≤ M.height x → k * min t (2*d) ≤ M.energy x := by
  classical
  let c := min t (2*d)
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    change (k+1)*c ≤ M.energy x
    by_cases hns : ¬ M.singular x
    · have h1 := Nat.mul_le_mul_left (k+1) (Nat.min_le_left t (2*d))
      have h2 := Nat.mul_le_mul_left t hx
      calc
        (k+1)*c ≤ (k+1)*t := h1
        _ = t*(k+1) := by simp [Nat.mul_comm]
        _ ≤ t*M.height x := h2
        _ ≤ _ := P.nonsingular_lower x hns
    have hs : M.singular x := Classical.byContradiction hns
    by_cases hlarge : ∃ I ∈ M.incident x, c ≤ I
    · obtain ⟨I,hI,hcI⟩ := hlarge
      obtain ⟨y,hy⟩ := P.delete_exists x I hI
      have hyh := P.delete_height x I y hy
      have hyn := ih y (by omega)
      have hye := P.delete_energy x I y hy
      change k*c ≤ M.energy y at hyn
      rw [Nat.add_mul,Nat.one_mul,hye]
      omega
    have hsmall : ∀ I ∈ M.incident x, I < c := by
      intro I hI
      exact Nat.lt_of_not_ge (fun h => hlarge ⟨I,hI,h⟩)
    obtain ⟨I,hI,hi⟩ := P.singular_incident x hs
    have hi' := hsmall I hI
    have hc : c = 2*d := by
      have h1 : c ≤ 2*d := Nat.min_le_right _ _
      omega
    have htc : 2*d ≤ t := by
      have h1 : c ≤ t := Nat.min_le_left _ _
      omega
    have cap : ∀ I ∈ M.incident x, I ≤ 2*d-1 := by
      intro J hJ
      have h := hsmall J hJ
      omega
    obtain ⟨L,hvalid,hH,hE,_⟩ := P.split x hs cap
    have hl := block_sum_lower (2*d) L
      (fun B hB => regular_block_lower hd htc (hvalid B hB))
    rw [hc,hE,Nat.mul_comm (k+1)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hx hH)) hl


#print axioms incident_induction
end YeoInduction
