import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra

/-!
General two-cell mixing obstruction for balanced cuts of a partial
index-one orthogonal array of strength k and length 2*k.

The proof uses just a triangle in the graph of k-subsets:
three cuts that differ pairwise by exchanging a single coordinate.
No finite search over alphabets, array orders, or values is involved.
-/
namespace OAGeneralCuts

universe u
open Finset

abbrev Word (k : ℕ) (A : Type u) := Fin (2*k) → A

def ProjectionInjective {k : ℕ} {A : Type u} (T : Word k A → Prop) : Prop :=
  ∀ ⦃x y : Word k A⦄, T x → T y → ∀ S : Finset (Fin (2*k)),
    S.card = k → (∀ i ∈ S, x i = y i) → x = y

def mix {k : ℕ} {A : Type u} (S : Finset (Fin (2*k))) (p : Bool)
    (x y : Word k A) : Word k A :=
  fun i => if i ∈ S then (if p then x i else y i) else (if p then y i else x i)

def HasJoin {k : ℕ} {A : Type u} (T : Word k A → Prop) (S : Finset (Fin (2*k)))
    (x y : Word k A) : Prop :=
  ∃ p : Bool, T (mix S p x y)

/-- If two half-cuts differ by exchanging two unequal coordinates, they cannot
both have codeword joins of the same orientation. -/
theorem exchange_incompatible {k : ℕ} {A : Type u} {T : Word k A → Prop}
    (hk : 2 ≤ k) (D : ProjectionInjective T)
    {x y : Word k A} {C : Finset (Fin (2*k))} {a b : Fin (2*k)}
    (ha : a ∉ C) (_hb : b ∉ C) (hab : a ≠ b) (hne : x a ≠ y a)
    (p : Bool)
    (h1 : T (mix (insert a C) p x y))
    (h2 : T (mix (insert b C) p x y)) : False := by
  classical
  let W : Finset (Fin (2*k)) := univ \ {a,b}
  have hW : W.card = 2*k-2 := by
    dsimp [W]
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [hab]
  have hcap : k ≤ W.card := by
    rw [hW]; omega
  obtain ⟨S, hSW, hS⟩ := exists_subset_card_eq hcap
  have he : mix (insert a C) p x y = mix (insert b C) p x y := by
    apply D h1 h2 S hS
    intro i hi
    have hiW := hSW hi
    have hia : i ≠ a := by
      intro e
      subst i
      simp [W] at hiW
    have hib : i ≠ b := by
      intro e
      subst i
      simp [W] at hiW
    simp [mix, hia, hib]
  have hv := congrFun he a
  cases p <;> simp [mix, hab, ha] at hv <;> exact hne (by solve_by_elim)

/-- In all balanced cuts there cannot always be a mixed codeword,
unless x or y is itself a codeword. -/
theorem join_obstruction {k : ℕ} {A : Type u} {T : Word k A → Prop}
    (hk : 2 ≤ k) (D : ProjectionInjective T) (x y : Word k A)
    (H : ∀ S : Finset (Fin (2*k)), S.card = k → HasJoin T S x y) :
    T x ∨ T y := by
  classical
  let E : Finset (Fin (2*k)) := univ.filter (fun i => x i ≠ y i)
  have hE : ∀ i, i ∈ E ↔ x i ≠ y i := by simp [E]
  by_cases hsmall : E.card ≤ k
  · have huniv : k ≤ (univ : Finset (Fin (2*k))).card := by simp; omega
    obtain ⟨S,hES,_,hS⟩ := exists_subsuperset_card_eq (subset_univ E) hsmall huniv
    obtain ⟨p,hp⟩ := H S hS
    have outside : ∀ i ∉ S, x i = y i := by
      intro i hi
      by_contra hn
      exact hi (hES ((hE i).2 hn))
    cases p
    · right
      have he : mix S false x y = y := by
        funext i
        by_cases hi : i ∈ S
        · simp [mix, hi]
        · simp [mix, hi, outside i hi]
      exact he ▸ hp
    · left
      have he : mix S true x y = x := by
        funext i
        by_cases hi : i ∈ S
        · simp [mix, hi]
        · simp [mix, hi, outside i hi]
      exact he ▸ hp
  · have hlarge : 2 < E.card := by omega
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hlarge
    let W : Finset (Fin (2*k)) := univ \ {a,b,c}
    have hW : W.card = 2*k-3 := by
      dsimp [W]
      rw [card_sdiff_of_subset (subset_univ _)]
      simp [hab,hac,hbc]
    have hcap : k-1 ≤ W.card := by rw [hW]; omega
    obtain ⟨C,hCW,hC⟩ := exists_subset_card_eq hcap
    have haC : a ∉ C := by
      intro h; simpa [W] using hCW h
    have hbC : b ∉ C := by
      intro h; simpa [W] using hCW h
    have hcC : c ∉ C := by
      intro h; simpa [W] using hCW h
    have hcard : ∀ i ∉ C, (insert i C).card = k := by
      intro i hi; rw [card_insert_of_notMem hi,hC]; omega
    obtain ⟨p,hp⟩ := H (insert a C) (hcard a haC)
    obtain ⟨q,hq⟩ := H (insert b C) (hcard b hbC)
    obtain ⟨r,hr⟩ := H (insert c C) (hcard c hcC)
    have hor : p = q ∨ p = r ∨ q = r := by
      cases p <;> cases q <;> cases r <;> decide
    rcases hor with h | h | h
    · subst q
      exact (exchange_incompatible hk D haC hbC hab ((hE a).1 ha) p hp hq).elim
    · subst r
      exact (exchange_incompatible hk D haC hcC hac ((hE a).1 ha) p hp hr).elim
    · subst r
      exact (exchange_incompatible hk D hbC hcC hbc ((hE b).1 hb) q hq hr).elim

/-- A directed two-edge path through support words on the cut.
The two edges may run around a 2-cycle, but neither may be a loop. -/
def Path {k : ℕ} {A : Type u} (T : Word k A → Prop)
    (S : Finset (Fin (2*k))) (x y : Word k A) : Prop :=
  ∃ u v w : Word k A, T u ∧ T v ∧ T w ∧ u ≠ v ∧ v ≠ w ∧
    x = mix S true u v ∧ y = mix S true v w

theorem path_gives_joins {k : ℕ} {A : Type u} {T : Word k A → Prop}
    {S : Finset (Fin (2*k))} {x y : Word k A} (H : Path T S x y) :
    HasJoin T S x y ∧ HasJoin T S y x := by
  obtain ⟨u,v,w,_,hv,_,_,_,rfl,rfl⟩ := H
  have he1 : mix S false (mix S true u v) (mix S true v w) = v := by
    funext i
    by_cases hi : i ∈ S <;> simp [mix, hi]
  have he2 : mix S true (mix S true v w) (mix S true u v) = v := by
    funext i
    by_cases hi : i ∈ S <;> simp [mix, hi]
  exact ⟨⟨false,he1.symm ▸ hv⟩,⟨true,he2.symm ▸ hv⟩⟩

theorem edge_off {k : ℕ} {A : Type u} {T : Word k A → Prop}
    (D : ProjectionInjective T) {S : Finset (Fin (2*k))} (hS : S.card = k)
    {u v : Word k A} (hu : T u) (hv : T v) (hne : u ≠ v) :
    ¬ T (mix S true u v) := by
  classical
  intro he
  have h1 : mix S true u v = u := by
    apply D he hu S hS
    intro i hi; simp [mix, hi]
  let V : Finset (Fin (2*k)) := univ \ S
  have hV : V.card = k := by
    dsimp [V]
    rw [card_sdiff_of_subset (subset_univ _),hS]
    simp
    omega
  have h2 : mix S true u v = v := by
    apply D he hv V hV
    intro i hi
    simp [V] at hi
    simp [mix, hi]
  exact hne (h1.symm.trans h2)

theorem path_off {k : ℕ} {A : Type u} {T : Word k A → Prop}
    (D : ProjectionInjective T) {S : Finset (Fin (2*k))} (hS : S.card = k)
    {x y : Word k A} (H : Path T S x y) : ¬ T x ∧ ¬ T y := by
  obtain ⟨u,v,w,hu,hv,hw,huv,hvw,rfl,rfl⟩ := H
  exact ⟨edge_off D hS hu hv huv,edge_off D hS hv hw hvw⟩

/-- General combinatorial obstruction for two-error rank rigidity:
for any two cells, some balanced cut admits no directed two-edge path
in either ordering. -/
theorem exists_no_path {k : ℕ} {A : Type u} {T : Word k A → Prop}
    (hk : 2 ≤ k) (D : ProjectionInjective T) (x y : Word k A) :
    ∃ S : Finset (Fin (2*k)), S.card = k ∧ ¬ Path T S x y ∧ ¬ Path T S y x := by
  classical
  by_contra H
  push Not at H
  have hp : ∀ S : Finset (Fin (2*k)), S.card = k → Path T S x y ∨ Path T S y x := by
    intro S hS
    by_cases hh : Path T S x y
    · exact Or.inl hh
    · exact Or.inr (H S hS hh)
  have joins : ∀ S : Finset (Fin (2*k)), S.card = k → HasJoin T S x y := by
    intro S hS
    rcases hp S hS with H1 | H2
    · exact (path_gives_joins H1).1
    · exact (path_gives_joins H2).2
  have hcap : k ≤ (univ : Finset (Fin (2*k))).card := by simp; omega
  obtain ⟨S,_,hS⟩ := exists_subset_card_eq hcap
  have hoff : ¬ T x ∧ ¬ T y := by
    rcases hp S hS with H1 | H2
    · exact path_off D hS H1
    · exact ⟨(path_off D hS H2).2,(path_off D hS H2).1⟩
  exact (join_obstruction hk D x y joins).elim hoff.1 hoff.2

end OAGeneralCuts

#print axioms OAGeneralCuts.exchange_incompatible
#print axioms OAGeneralCuts.join_obstruction
#print axioms OAGeneralCuts.exists_no_path
