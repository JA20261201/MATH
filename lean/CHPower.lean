import CHBase
import Mathlib.Data.Finset.Prod

/-!
# Lexicographic amplification of a finite triangle threshold

The algebraic transfer is independent of the proof of the input threshold.
The pinned external instantiation is in supplements/ch96a/Finite.lean.
-/

open Finset
open scoped Classical
noncomputable section
namespace CH

variable {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {X : Finset α} {Y : Finset β} {a b : ℕ}

/-- Each vertex of R is replaced by a copy of S. -/
def lexGraph (R : α → α → Prop) (S : β → β → Prop) (x y : α × β) : Prop :=
  R x.1 y.1 ∨ x.1 = y.1 ∧ S x.2 y.2

theorem lexGraph_oriented (o : Oriented R X) (p : Oriented S Y) :
    Oriented (lexGraph R S) (X ×ˢ Y) := by
  intro x hx y hy e f
  obtain ⟨a,b⟩ := mem_product.mp hx
  obtain ⟨c,d⟩ := mem_product.mp hy
  rcases e with e|⟨eq,e⟩ <;> rcases f with f|⟨fg,f⟩
  · exact o _ a _ c e f
  · rw [fg] at e
    exact o _ a _ a e e
  · rw [eq] at f
    exact o _ c _ c f f
  · exact p _ b _ d e f

private theorem outer_constant (o : Oriented R X) (f : Free R X) {x y z : α}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (g : R y z ∨ y = z) (k : R z x ∨ z = x) : ¬ R x y := by
  intro a
  rcases g with g | rfl <;> rcases k with k | rfl
  · exact f x hx y hy z hz a g k
  · exact o _ hx _ hy a g
  · exact o _ hx _ hy a k
  · exact o _ hy _ hy a a

theorem lexGraph_free (o : Oriented R X) (f : Free R X) (g : Free S Y) :
    Free (lexGraph R S) (X ×ˢ Y) := by
  intro x hx y hy z hz e l k
  obtain ⟨ax,bx⟩ := mem_product.mp hx
  obtain ⟨ay,by'⟩ := mem_product.mp hy
  obtain ⟨az,bz⟩ := mem_product.mp hz
  have a : R x.1 y.1 ∨ x.1 = y.1 := e.imp_right And.left
  have b : R y.1 z.1 ∨ y.1 = z.1 := l.imp_right And.left
  have c : R z.1 x.1 ∨ z.1 = x.1 := k.imp_right And.left
  exact g _ bx _ by' _ bz (e.resolve_left (outer_constant o f ax ay az b c)).2
    (l.resolve_left (outer_constant o f ay az ax c a)).2
    (k.resolve_left (outer_constant o f az ax ay a b)).2

theorem lexGraph_degree (o : Oriented R X) (low : ∀ x ∈ X, a ≤ (out R X x).card)
    (low' : ∀ y ∈ Y, b ≤ (out S Y y).card) :
    ∀ xy ∈ X ×ˢ Y, a*Y.card+b ≤ (out (lexGraph R S) (X ×ˢ Y) xy).card := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  let A := out R X x ×ˢ Y
  let B := ({x} : Finset α) ×ˢ out S Y y
  have di : Disjoint A B := by
    refine disjoint_left.mpr fun z za zb => ?_
    have e := (mem_filter.mp (mem_product.mp za).1).2
    rw [mem_singleton.mp (mem_product.mp zb).1] at e
    exact o x hx x hx e e
  have sub : A ∪ B ⊆ out (lexGraph R S) (X ×ˢ Y) (x,y) := by
    intro z hz
    rcases mem_union.mp hz with l|r
    · obtain ⟨u,v⟩ := mem_product.mp l
      obtain ⟨a',e⟩ := mem_filter.mp u
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a',v⟩,Or.inl e⟩
    · obtain ⟨u,v⟩ := mem_product.mp r
      have eq := mem_singleton.mp u
      obtain ⟨s,e⟩ := mem_filter.mp v
      exact mem_filter.mpr ⟨mem_product.mpr ⟨eq.symm ▸ hx,s⟩,Or.inr ⟨eq.symm,e⟩⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint di] at le
  unfold A B at le
  rw [card_product, card_product, card_singleton, one_mul] at le
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (low x hx)) (low' y hy)).trans le

/-- A uniform finite threshold, expressed without real division. -/
def Forcing (p q : ℕ) : Prop :=
  ∀ (A : Type) (G : A → A → Prop) (W : Finset A), W.Nonempty → Oriented G W →
    (∀ x ∈ W, p*W.card ≤ q*(out G W x).card) → ¬ Free G W

/-- A lexicographic square strictly reduces the positive integral deficit
p*n-q*a whenever q*a is strictly larger than p*(n-1). -/
private theorem descent {p q n : ℕ} (pos : 0 < n) (small : q*a < p*n)
    (close : p*(n-1) < q*a) :
    q*(a*n+a) < p*(n*n) →
      p*(n*n) - q*(a*n+a) < p*n - q*a ∧ p*(n*n-1) < q*(a*n+a) := by
  intro lt
  have k : p*(n-1)+p = p*n := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
  have t := Nat.mul_lt_mul_of_pos_right close pos
  have j := congrArg (· * n) k
  have u : p*(n*n-1)+p = p*(n*n) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.mul_pos pos pos)]
  have b : p*(n*n) + q*a < p*n + q*(a*n+a) := by linarith only [j,t]
  omega

/-- The uniform forcing fraction p/q implies the finite strict threshold
q times the minimum outdegree greater than p times the order minus one.
Only finite graph products and strong induction are used. -/
theorem forcing_shift {p q : ℕ} (bound : Forcing p q) (A : Type)
    (G : A → A → Prop) (W : Finset A) (k : ℕ) (ne : W.Nonempty) (o : Oriented G W)
    (low : ∀ x ∈ W, k ≤ (out G W x).card) (close : p*(W.card-1) < q*k) :
    ¬ Free G W := by
  induction eqn : p*W.card - q*k using Nat.strong_induction_on generalizing A k with
  | ind t ih =>
    intro f
    have gap : q*k < p*W.card := by
      by_contra! h
      exact bound A G W ne o (fun x hx => h.trans (Nat.mul_le_mul_left q (low x hx))) f
    have oo := lexGraph_oriented o o
    have ff := lexGraph_free o f f
    have dd := lexGraph_degree o low low
    have nn : (W ×ˢ W).Nonempty := ne.product ne
    have big : q*(k*W.card+k) < p*(W.card*W.card) := by
      by_contra! h
      rw [← card_product] at h
      exact bound _ _ _ nn oo (fun x hx => h.trans (Nat.mul_le_mul_left q (dd x hx))) ff
    obtain ⟨lt,step⟩ := descent (card_pos.mpr ne) gap close big
    rw [← card_product] at step lt
    rw [eqn] at lt
    exact ih _ lt _ _ _ _ nn oo dd step rfl ff

end CH

#print axioms CH.lexGraph_oriented
#print axioms CH.lexGraph_free
#print axioms CH.lexGraph_degree
#print axioms CH.forcing_shift
