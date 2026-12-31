import Std

/-!
Arithmetic part of the repeated-slot obstruction.
This is a standalone Lean 4.37.1 / Std module. All ring hypotheses are explicit.
The passage from flat images to equations in a quotient is explained in the note.
-/
namespace OARepeat
open Lean.Grind

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {R : Type} [CommRing R] {q : Nat}

def word (x : Fin q → R) : List (Fin q) → R
  | [] => 1
  | i :: l => x i * word x l

theorem word_append (x : Fin q → R) (l k : List (Fin q)) :
    word x (l ++ k) = word x l * word x k := by
  induction l with
  | nil => simp only [List.nil_append, word, Semiring.one_mul]
  | cons a l ih => simp only [List.cons_append, word, ih, Semiring.mul_assoc]

theorem word_perm (x : Fin q → R) {l k : List (Fin q)} (h : l.Perm k) :
    word x l = word x k := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [word, ih]
  | swap i j l => simp only [word]; grind
  | trans _ _ h k => exact h.trans k

private theorem duplicate {l : List (Fin q)} (h : ¬ l.Nodup) :
    ∃ i t, l.Perm (i :: i :: t) := by
  induction l with
  | nil => exact (h List.nodup_nil).elim
  | cons i l ih =>
    by_cases hm : i ∈ l
    · exact ⟨i, l.erase i, List.Perm.cons i (List.perm_cons_erase hm)⟩
    · obtain ⟨j,t,hjt⟩ := ih (fun n => h (List.nodup_cons.mpr ⟨hm,n⟩))
      exact ⟨j, i :: t, (List.Perm.cons i hjt).trans
        ((List.Perm.swap j i (j :: t)).trans (List.Perm.cons j (List.Perm.swap j i t)))⟩

theorem long_word (x : Fin q → R) (l : List (Fin q)) (h : q < l.length) :
    ∃ i t, word x l = (x i * x i) * word x t := by
  have hn : ¬ l.Nodup := by
    intro hl
    have hb := hl.length_le_of_subset (l₂ := List.finRange q)
      (fun i _ => List.mem_finRange i)
    rw [List.length_finRange] at hb
    omega
  obtain ⟨i,t,hp⟩ := duplicate hn
  exact ⟨i,t, by rw [word_perm x hp, word, word, Semiring.mul_assoc]⟩

/-- Finite additive closure. In characteristic two this is the F₂-span. -/
inductive Lin (P : R → Prop) : R → Prop where
  | atom {a : R} (ha : P a) : Lin P a
  | zero : Lin P 0
  | add {a b : R} (ha : Lin P a) (hb : Lin P b) : Lin P (a+b)

def Hom (x : Fin q → R) (n : Nat) : R → Prop :=
  Lin (fun a => ∃ l, List.length l = n ∧ word x l = a)

def Sq (x : Fin q → R) : R → Prop :=
  Lin (fun a => ∃ i, x i * x i = a)

theorem word_hom (x : Fin q → R) (l : List (Fin q)) :
    Hom x l.length (word x l) := Lin.atom ⟨l,rfl,rfl⟩

theorem hom_mul {x : Fin q → R} {a b : R} {m n : Nat}
    (ha : Hom x m a) (hb : Hom x n b) : Hom x (m+n) (a*b) := by
  unfold Hom at *
  induction ha with
  | zero => rw [Semiring.zero_mul]; exact Lin.zero
  | add _ _ ih jh => rw [Semiring.right_distrib]; exact Lin.add ih jh
  | atom ha =>
    obtain ⟨l,hl,rfl⟩ := ha
    induction hb with
    | zero => rw [Semiring.mul_zero]; exact Lin.zero
    | add _ _ ih jh => rw [Semiring.left_distrib]; exact Lin.add ih jh
    | atom hb =>
      obtain ⟨k,hk,rfl⟩ := hb
      exact Lin.atom ⟨l ++ k, by rw [List.length_append, hl, hk], word_append x l k⟩

theorem sq_hom {x : Fin q → R} {a : R} (ha : Sq x a) : Hom x 2 a := by
  unfold Sq at ha
  induction ha with
  | zero => exact Lin.zero
  | add _ _ ih jh => exact Lin.add ih jh
  | atom ha =>
    obtain ⟨i,rfl⟩ := ha
    exact Lin.atom ⟨[i,i], rfl, by simp only [word, Semiring.mul_one]⟩

/-- The r-fold Frobenius in characteristic two. -/
def fr (r : Nat) (a : R) : R :=
  match r with
  | 0 => a
  | k+1 => fr k a * fr k a

theorem fr_mul (r : Nat) (a b : R) : fr r (a*b) = fr r a * fr r b := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [fr, ih]; grind

theorem fr_zero (r : Nat) : fr r (0 : R) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [fr, ih, Semiring.zero_mul]

theorem hom_fr {x : Fin q → R} {a : R} {m : Nat} (r : Nat)
    (ha : Hom x m a) : Hom x (m * 2^r) (fr r a) := by
  induction r with
  | zero => simpa only [Nat.pow_zero, Nat.mul_one, fr] using ha
  | succ r ih =>
    rw [fr, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    exact hom_mul ih ih

/-- If all variable squares kill a quadratic error, every long context kills it. -/
theorem killLong {x : Fin q → R} {a b : R}
    (h : ∀ t, a * (x t * x t) = b * (x t * x t))
    {n : Nat} {z : R} (hn : q < n) (hz : Hom x n z) : a*z = b*z := by
  unfold Hom at hz
  induction hz with
  | zero => rw [Semiring.mul_zero, Semiring.mul_zero]
  | add _ _ ih jh => rw [Semiring.left_distrib, Semiring.left_distrib, ih, jh]
  | atom hz =>
    obtain ⟨l,hl,rfl⟩ := hz
    obtain ⟨i,t,hp⟩ := long_word x l (by omega)
    rw [hp, ← Semiring.mul_assoc, h i, Semiring.mul_assoc]

theorem killPower {x : Fin q → R} {a b : R}
    (ha : Hom x 2 a) (hb : Hom x 2 b)
    (h : ∀ t, a * (x t * x t) = b * (x t * x t))
    (r : Nat) {n : Nat} {z : R} (hz : Hom x n z)
    (hn : q+2 < n + 2*2^r) : fr r a*z = fr r b*z := by
  induction r generalizing n z with
  | zero => exact killLong h (by simp at hn; omega) hz
  | succ r ih =>
    rw [Nat.pow_succ] at hn
    have h₁ := ih (hom_mul (hom_fr r ha) hz) (by omega)
    have h₂ := ih (hom_mul (hom_fr r hb) hz) (by omega)
    rw [fr, fr, Semiring.mul_assoc, h₁, Semiring.mul_assoc]
    rw [← Semiring.mul_assoc, CommSemiring.mul_comm (fr r b) (fr r a),
        Semiring.mul_assoc, h₂]

section Binary
variable [IsCharP R 2]

theorem fr_add (r : Nat) (a b : R) : fr r (a+b) = fr r a + fr r b := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [fr, ih]; grind

/-- Three pair equations, after the two divisions by two described in the note.
The first hypotheses use the repeated letter. The last one uses three distinct
letters. Diagonal cases of the desired conclusion need no hypotheses. -/
def Cycles (x : Fin q → R) (g : Fin q → Fin q → R) : Prop :=
  (∀ i j, i ≠ j → Sq x (g i j)) ∧
  (∀ i j, i ≠ j → x i * (x i*x j + g i j) = 0) ∧
  (∀ i j, i ≠ j → x j * (x i*x j + g i j) = 0) ∧
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    x k * (x i*x j + g i j) = x j * (x i*x k + g i k))

theorem allSquaresKill {x : Fin q → R} {g : Fin q → Fin q → R}
    (hc : Cycles x g) (i j : Fin q) :
    ∃ b, Sq x b ∧ ∀ t, (x i * x j) * (x t * x t) = b * (x t * x t) := by
  by_cases hij : i = j
  · subst j; exact ⟨x i*x i, Lin.atom ⟨i,rfl⟩, fun _ => rfl⟩
  obtain ⟨hs,hi,hj,hk⟩ := hc
  refine ⟨g i j, hs i j hij, ?_⟩
  intro t
  have ht : x t * (x t * (x i*x j + g i j)) = 0 := by
    by_cases hit : i = t
    · subst t; rw [hi i j hij, Semiring.mul_zero]
    by_cases hjt : j = t
    · subst t; rw [hj i j hij, Semiring.mul_zero]
    rw [hk i j t hij hit hjt, ← Semiring.mul_assoc, CommSemiring.mul_comm (x t),
        Semiring.mul_assoc, hj i t hit, Semiring.mul_zero]
  grind

/-- A sum of squares can be substituted under a power and a fixed context. -/
private theorem sqUnder {x : Fin q → R} (P : R → Prop) (p0 : P 0)
    (padd : ∀ {u v}, P u → P v → P (u+v))
    (r : Nat) (z : R) {a : R} (h : Sq x a)
    (hp : ∀ i, P (fr (r+1) (x i) * z)) : P (fr r a * z) := by
  unfold Sq at h
  induction h with
  | zero => rw [fr_zero, Semiring.zero_mul]; exact p0
  | add _ _ ih jh => rw [fr_add, Semiring.right_distrib]; exact padd ih jh
  | atom ha =>
    obtain ⟨i,rfl⟩ := ha
    rw [fr_mul]; exact hp i

/-- In any sufficiently high total degree, group letters into pairs,
then replace each pair by squares without lowering the total degree. -/
theorem halve {x : Fin q → R} {g : Fin q → Fin q → R}
    (hc : Cycles x g) (P : R → Prop) (p0 : P 0)
    (padd : ∀ {u v}, P u → P v → P (u+v))
    (r m : Nat) (l : List (Fin q)) (hl : l.length = m*2)
    {n : Nat} {z : R} (hz : Hom x n z) (hn : q+2 < n + l.length * 2^r)
    (hp : ∀ k : List (Fin q), k.length = m → P (fr (r+1) (word x k) * z)) :
    P (fr r (word x l) * z) := by
  induction m generalizing l n z with
  | zero =>
    have he : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst l
    have hs := hp [] rfl
    have hone : fr r (1 : R) = 1 := by
      clear hp hn hs
      induction r with
      | zero => rfl
      | succ r ih => rw [fr, ih, Semiring.mul_one]
    simpa only [word, fr, hone, Semiring.mul_one] using hs
  | succ m ih =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      cases l with
      | nil => simp only [List.length_cons, List.length_nil] at hl; omega
      | cons j l =>
        simp only [List.length_cons, Nat.succ_mul] at hl hn
        obtain ⟨b,hb,h⟩ := allSquaresKill hc i j
        have ha : Hom x 2 (x i * x j) :=
          Lin.atom ⟨[i,j],rfl, by simp only [word, Semiring.mul_one]⟩
        have hab := killPower ha (sq_hom hb) h r
          (hom_mul (hom_fr r (word_hom x l)) hz) (by omega)
        rw [word, word, ← Semiring.mul_assoc, fr_mul, Semiring.mul_assoc, hab]
        apply sqUnder P p0 padd r _ hb
        intro k
        have hx : Hom x 1 (x k) :=
          Lin.atom ⟨[k],rfl, by simp only [word, Semiring.mul_one]⟩
        rw [← Semiring.mul_assoc, CommSemiring.mul_comm (fr (r+1) (x k)), Semiring.mul_assoc]
        apply ih l (by omega) (hom_mul (hom_fr (r+1) hx) hz)
          (by rw [Nat.pow_succ, Nat.one_mul]; omega)
        intro t ht
        have hkt := hp (k :: t) (by simp only [List.length_cons, ht])
        rw [word, fr_mul, CommSemiring.mul_comm (fr (r+1) (x k)), Semiring.mul_assoc] at hkt
        exact hkt

def Pure (x : Fin q → R) (r : Nat) : R → Prop :=
  Lin (fun a => ∃ i, fr r (x i) = a)

theorem compress {x : Fin q → R} {g : Fin q → Fin q → R}
    (hc : Cycles x g) (m r : Nat) (l : List (Fin q))
    (hl : l.length = 2^m) (hn : q+2 < l.length * 2^r) :
    Pure x (r+m) (fr r (word x l)) := by
  induction m generalizing r l with
  | zero =>
    cases l with
    | nil => simp at hl
    | cons i l =>
      have he : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
      subst l
      rw [word, word, Semiring.mul_one]
      exact Lin.atom ⟨i,rfl⟩
  | succ m ih =>
    have hz : Hom x 0 1 := Lin.atom ⟨[],rfl,rfl⟩
    rw [← Semiring.mul_one (fr r (word x l))]
    apply halve hc _ Lin.zero (fun hu hv => Lin.add hu hv) r (2^m) l
      (by rw [hl, Nat.pow_succ]) hz (by simpa only [Nat.zero_add] using hn)
    intro k hk
    rw [Semiring.mul_one, show r + (m+1) = (r+1) + m by omega]
    apply ih (r+1) k hk
    rw [hl, Nat.pow_succ, Nat.mul_right_comm] at hn
    rw [hk, Nat.pow_succ, ← Nat.mul_assoc]
    exact hn

/-- For D=2^m at least q+3, the q pure powers span all degree-D words. -/
theorem purePowers {x : Fin q → R} {g : Fin q → Fin q → R}
    (hc : Cycles x g) (m : Nat) (h : q+3 ≤ 2^m) (l : List (Fin q))
    (hl : l.length = 2^m) : Pure x m (word x l) := by
  have hn : q+2 < l.length * 2^0 := by simp only [hl, Nat.pow_zero, Nat.mul_one]; omega
  simpa only [Nat.zero_add, fr] using compress hc m 0 l hl hn

end Binary

/-- The three lifted equations with a common missing letter. -/
def cycSum (ai aj ak bi bj bk ci cj ck u v w : R) : R :=
  (ai*bj + aj*bi + 2*u)*ck + (ai*cj + aj*ci + 2*v)*bk +
  (bi*cj + bj*ci + 2*w)*ak

theorem doubleRepeated (ai aj bi bj ci cj u v w : R) :
    cycSum ai aj ai bi bj bi ci cj ci u v w =
    2 * (ai*bj*ci + aj*bi*ci + ai*bi*cj + u*ci + v*bi + w*ai) := by
  unfold cycSum
  grind

theorem doubleDistinct (ai aj ak bi bj bk ci cj ck u v w u' v' w' : R) :
    cycSum ai aj ak bi bj bk ci cj ck u v w -
    cycSum ai ak aj bi bk bj ci ck cj u' v' w' =
    2 * ((u*ck + v*bk + w*ak) - (u'*cj + v'*bj + w'*aj)) := by
  unfold cycSum
  grind

section Odd
variable {I : Type}
def Skew (a b c : I → R) : Prop :=
  ∀ i j, i ≠ j → (a i*b j + a j*b i = 0) ∧
    (a i*c j + a j*c i = 0) ∧ (b i*c j + b j*c i = 0)

variable {a b c : I → R}

/-- A two-equal triangle vanishes over any commutative ring with no 2-torsion. -/
theorem triangle (h2 : ∀ x : R, x+x = 0 → x = 0)
    (h : Skew a b c) (i j : I) (hij : i ≠ j) :
    a i*b i*c j = 0 ∧ a i*b j*c i = 0 ∧ a j*b i*c i = 0 := by
  obtain ⟨hab,hac,hbc⟩ := h i j hij
  have p := congrArg (fun y => y * c i) hab
  have t := congrArg (fun y => y * b i) hac
  have u := congrArg (fun y => y * a i) hbc
  constructor
  · apply h2; grind
  constructor
  · apply h2; grind
  · apply h2; grind

theorem threeDistinct (h2 : ∀ x : R, x+x = 0 → x = 0)
    (h : Skew a b c) (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    a i * a j * b k = 0 := by
  have p := congrArg (fun y => y * a k) (h i j hij).1
  have t := congrArg (fun y => y * a j) (h i k hik).1
  have u := congrArg (fun y => y * a i) (h j k hjk).1
  apply h2; grind

/-- Every surviving monomial of multidegree (2,1,1) is pure. -/
theorem quartic (h2 : ∀ x : R, x+x = 0 → x = 0)
    (h : Skew a b c) (i j k l : I) (hn : a i*a j*b k*c l ≠ 0) :
    i = j ∧ j = k ∧ k = l := by
  by_cases hkl : k = l
  · subst l
    have hik : i = k := by
      apply Classical.byContradiction; intro hi
      have hi' := (triangle h2 h k i (Ne.symm hi)).2.2
      grind
    have hjk : j = k := by
      apply Classical.byContradiction; intro hj
      have hj' := (triangle h2 h k j (Ne.symm hj)).2.2
      grind
    exact ⟨hik.trans hjk.symm,hjk,rfl⟩
  have hik : i ≠ k := by
    intro hi; subst i; have hp := (triangle h2 h k l hkl).1
    grind
  have hjk : j ≠ k := by
    intro hj; subst j; have hp := (triangle h2 h k l hkl).1
    grind
  by_cases hij : i = j
  · subst j
    by_cases hil : i = l
    · subst l
      have hp := (triangle h2 h i k hik).2.1
      grind
    have hp := (triangle h2 h i l hil).1
    have ht := congrArg (fun y => y * a i * c l) (h i k hik).1
    grind
  have hp := threeDistinct h2 h i j k hij hik hjk
  grind
end Odd

#print axioms doubleRepeated
#print axioms doubleDistinct
#print axioms triangle
#print axioms threeDistinct
#print axioms quartic

#print axioms long_word
#print axioms killPower
#print axioms allSquaresKill
#print axioms halve
#print axioms purePowers
end OARepeat
