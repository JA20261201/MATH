import Std

/- prop:grid. Zero-based: the last visible marker is at last = m-1
   (even) or d-1 (odd, d positive). F,G are N,X for even and X,N
   for odd. The monomial coordinate tables and the displayed vector
   lifts are inputs; no restriction to vectors supported on the markers.
   In particular the s=2 w-coordinates are not discarded from the space. -/
namespace Grid

structure Packet (M K : Type) [Zero M] [Sub M] [Zero K] where
  F : M -> M
  G : M -> M
  Y : M -> M
  T : M -> M
  F0 : F 0 = 0
  G0 : G 0 = 0
  Y0 : Y 0 = 0
  T0 : T 0 = 0
  sub0 : forall x : M, x - 0 = x
  same : forall x : M, x - x = 0
  last : Nat
  odd : Bool
  blocked : Bool
  mark : Nat -> M -> K
  w : Nat -> M -> K
  mark0 : forall j, mark j 0 = 0
  w0 : forall j, w j 0 = 0
  diff : forall j a b, mark j b = 0 -> mark j (a-b) = mark j a
  source : forall j, j <= last -> forall v, mark j (Y v) = w j (G v)
  relay : forall j, j < last -> forall x, w (j+1) (T x) = mark j (F x)
  obstruction : blocked = true -> forall x, mark last (F x) = 0
  v : Nat -> M
  visible : mark 0 (Y (v 0)) ≠ 0
  initial : exists x, F x = 0 ∧ T x = G (v 0)
  link : forall j, j < last -> exists x, F x = Y (v j) ∧ T x = G (v (j+1))
  endEven : blocked = false -> odd = false -> exists x, F x = Y (v last) ∧ T x = 0
  endOdd : blocked = false -> odd = true ->
    exists x q, F x = Y (v last) ∧ T x = G q ∧ Y q = 0

variable {M K : Type} [Zero M] [Sub M] [Zero K] (p : Packet M K)

def edge (a b : M) : Prop :=
  (exists q, p.Y q = a) ∧ exists x v, p.F x = a ∧ p.T x = p.G v ∧ p.Y v = b

def start (a : M) : Prop := edge p 0 a

def boundary (a : M) : Prop := exists v, p.G v = 0 ∧ p.Y v = a

def finish (a : M) : Prop :=
  if p.odd then a = 0 else (exists q, p.Y q = a) ∧ exists x, p.F x = a ∧ p.T x = 0

def stage : Nat -> M -> Prop
  | 0, a => finish p a
  | t+1, a => exists b, edge p a b ∧ stage t b

def lost (t : Nat) (a : M) : Prop :=
  exists b, boundary p b ∧ start p (a-b) ∧ stage p t (a-b)

def delay : Nat := if p.odd then 1 else 0

def head : M := p.Y (p.v 0)

theorem headStart : start p (head p) := by
  obtain ⟨x, f, t⟩ := p.initial
  exact ⟨⟨0, p.Y0⟩, x, p.v 0, f, t, rfl⟩

theorem zeroStage (t : Nat) : stage p t 0 := by
  induction t with
  | zero =>
    simp only [stage, finish]
    split
    · trivial
    · exact ⟨⟨0,p.Y0⟩, 0,p.F0,p.T0⟩
  | succ t ih =>
    exact ⟨0, ⟨⟨0,p.Y0⟩, 0,0,p.F0,p.T0.trans p.G0.symm,p.Y0⟩, ih⟩

theorem boundaryInvisible {b : M} (h : boundary p b) {j : Nat} (hj : j <= p.last) :
    p.mark j b = 0 := by
  obtain ⟨v, g, rfl⟩ := h
  rw [p.source j hj, g, p.w0]

theorem relayEdge {a b : M} (h : edge p a b) {j : Nat} (hj : j < p.last) :
    p.mark (j+1) b = p.mark j a := by
  obtain ⟨_, x, v, rfl, t, rfl⟩ := h
  rw [p.source (j+1) hj, ← t, p.relay j hj]

theorem earlyInvisible {t j : Nat} {a : M} (h : stage p t a)
    (hj : j <= p.last) (he : p.blocked = true ∨ j+t < p.last + delay p) :
    p.mark j a = 0 := by
  induction t generalizing j a with
  | zero =>
    simp only [stage, finish] at h
    split at h
    · rw [h, p.mark0]
    · rename_i even
      obtain ⟨_, x, rfl, tx⟩ := h
      by_cases hl : j < p.last
      · rw [← p.relay j hl, tx, p.w0]
      · have eq : j = p.last := by omega
        subst j
        have hd : delay p = 0 := by simp [delay, even]
        exact p.obstruction (he.resolve_right (by omega)) x
  | succ t ih =>
    obtain ⟨b, e, hb⟩ := h
    by_cases hl : j < p.last
    · rw [← relayEdge p e hl]
      exact ih hb hl (by rcases he with h1|h2; exact Or.inl h1; exact Or.inr (by omega))
    · have eq : j = p.last := by omega
      subst j
      obtain ⟨_, x, v, rfl, _⟩ := e
      have hd : delay p <= 1 := by unfold delay; split <;> omega
      exact p.obstruction (he.resolve_right (by omega)) x

theorem lateStage (free : p.blocked = false) {t j : Nat}
    (hj : j <= p.last) (ht : p.last + delay p <= j+t) :
    stage p t (p.Y (p.v j)) := by
  induction t generalizing j with
  | zero =>
    have eq : j = p.last := by omega
    subst j
    have even : p.odd = false := by
      cases h : p.odd
      · rfl
      · simp [delay, h] at ht; omega
    simp only [stage, finish, even, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨p.v p.last, rfl⟩, p.endEven free even⟩
  | succ t ih =>
    by_cases hl : j < p.last
    · obtain ⟨x,f,tx⟩ := p.link j hl
      exact ⟨p.Y (p.v (j+1)), ⟨⟨p.v j,rfl⟩,x,p.v (j+1),f,tx,rfl⟩, ih hl (by omega)⟩
    · have eq : j = p.last := by omega
      subst j
      refine ⟨0, ⟨⟨p.v p.last,rfl⟩, ?_⟩, zeroStage p t⟩
      cases e : p.odd with
      | false =>
        obtain ⟨x,f,tx⟩ := p.endEven free e
        exact ⟨x,0,f,tx.trans p.G0.symm,p.Y0⟩
      | true => exact p.endOdd free e

theorem lossTime (t : Nat) :
    lost p t (head p) ↔ p.blocked = false ∧ p.last + delay p <= t := by
  constructor
  · rintro ⟨b, hb, _, step⟩
    have hn : p.mark 0 (head p - b) ≠ 0 := by
      rw [p.diff _ _ _ (boundaryInvisible p hb (Nat.zero_le _))]
      exact p.visible
    have h := mt (earlyInvisible p step (Nat.zero_le _)) hn
    cases e : p.blocked <;> simp [e] at h ⊢ <;> omega
  · rintro ⟨free, ht⟩
    refine ⟨0, ⟨0,p.G0,p.Y0⟩, ?_⟩
    rw [p.sub0]
    exact ⟨headStart p, lateStage p free (Nat.zero_le _) (by omega)⟩

theorem boundaryLost {a : M} (ha : boundary p a) (t : Nat) : lost p t a := by
  refine ⟨a, ha, ?_⟩
  rw [p.same]
  exact ⟨⟨⟨0,p.Y0⟩,0,0,p.F0,p.T0.trans p.G0.symm,p.Y0⟩,zeroStage p t⟩

/- Visibility at the head is a complete test for nonloss in the live range
   if the remaining starting coordinates lie in the boundary. -/
theorem liveTest {a : M} {t : Nat}
    (rest : p.mark 0 a = 0 -> boundary p a)
    (time : p.blocked = true ∨ t < p.last + delay p) :
    lost p t a ↔ p.mark 0 a = 0 := by
  constructor
  · rintro ⟨b,hb,_,hs⟩
    rw [← p.diff _ a b (boundaryInvisible p hb (Nat.zero_le _))]
    exact earlyInvisible p hs (Nat.zero_le _) (by simpa using time)
  · exact fun h => boundaryLost p (rest h) t

/- Separate checks of both s=2 leakage cancellations. The input rows are
   coefficients on the actual vectors, not on a projection modulo W.
   even: Xx_i = z_i, [z_i]T = [Lv_i] = [w_i]N.
   odd: Nx_i = y_i, [y_i]T = [v_i] = [w_i]X.
   The single identity works in both parities with F,G interchanged. -/
theorem shortTail {x v : M} (h : p.F x = 0) (tx : p.T x = p.G v)
    (off z : M -> K) (j : Nat)
    (rowG : forall q, z (p.G q) = off q)
    (rowT : forall q, z (p.T q) = p.w j (p.F q)) :
    off v = 0 := by
  rw [← rowG, ← tx, rowT, h, p.w0]

theorem otherStarts {a : M} (ha : start p a) {j : Nat} (hj : j < p.last) :
    p.mark (j+1) a = 0 :=
  (relayEdge p ha hj).trans (p.mark0 j)

structure Pair (e o : Packet M K) where
  even : e.odd = false
  odd : o.odd = true
  atLeastTwo : 1 <= o.last ∨ o.blocked = true
  lengthBound : e.blocked = false -> o.blocked = false ∧ o.last <= e.last
  L : M -> M
  XL : forall x, e.G (L x) = 0
  LY : forall x, L (e.Y x) = e.Y (L x)
  Yeq : o.Y = e.Y
  top : o.v 0 = L (e.v 0)

variable {e o : Packet M K} (c : Pair e o)

theorem arrow (t : Nat) :
    c.L (head e) = head o ∧ lost e t (head o) ∧
    (¬ lost o (t+1) (c.L (head e)) ↔ o.blocked = true ∨ t < o.last) ∧
    (¬ lost o (t+1) (head o) -> ¬ lost e t (head e)) := by
  have cup : c.L (head e) = head o := by unfold head; rw [c.LY, c.Yeq, c.top]
  have killed : boundary e (head o) := by
    unfold head
    rw [c.Yeq, c.top]
    exact ⟨c.L (e.v 0), c.XL _, rfl⟩
  refine ⟨cup, boundaryLost e killed t, ?_, ?_⟩
  · rw [cup, lossTime]
    cases b : o.blocked <;> simp [delay, c.odd] <;> omega
  · rw [lossTime, lossTime]
    rintro h ⟨free, a⟩
    obtain ⟨g, n⟩ := c.lengthBound free
    apply h
    refine ⟨g, ?_⟩
    simp [delay, c.even, c.odd] at a ⊢
    omega

theorem initialCup : ¬ lost o 1 (c.L (head e)) := by
  apply ((arrow c 0).2.2.1).mpr
  exact c.atLeastTwo.symm

end Grid
#print axioms Grid.edge
#print axioms Grid.start
#print axioms Grid.boundary
#print axioms Grid.finish
#print axioms Grid.stage
#print axioms Grid.lost
#print axioms Grid.delay
#print axioms Grid.head
#print axioms Grid.headStart
#print axioms Grid.zeroStage
#print axioms Grid.boundaryInvisible
#print axioms Grid.relayEdge
#print axioms Grid.earlyInvisible
#print axioms Grid.lateStage
#print axioms Grid.lossTime
#print axioms Grid.boundaryLost
#print axioms Grid.liveTest
#print axioms Grid.shortTail
#print axioms Grid.otherStarts
#print axioms Grid.arrow
#print axioms Grid.initialCup
