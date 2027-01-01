import Std

/-!
# Array and cycle identities for finite-index coarse transfer

Source: Hexagon 2612.13377v1, "Finite-index transfer and a sharp criterion
for realizing coarse extensions", Sections 2--4. In particular:
eq:arrays (array multiplication), eq:loop and the following cycle-gauge
argument, eq:transport and eq:ordinary (telescoping transport).

We formalize abstract groups via their defining operation laws and
actions. A base action and its representatives are supplied; the edge
cocycle and multiplication/inverse laws are proved. We prove the exact
cycle criterion for two lists of edges with equal projected edges:
their loop products are kernel-conjugate iff a kernel gauge closes.

The subgroup transport is proved also for an admissible domain closed
under multiplication, without extending its homomorphism to all edges.
The subgroup/coinvariant category, prescribed coarse loop orbits,
genuine extension construction as a categorical pushout, and final
essential-surjectivity theorem are not formalized here.
-/
namespace CoarseTransfer

universe u v w

structure GroupData (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

structure Hom {E : Type u} {G : Type v} (E' : GroupData E) (G' : GroupData G) where
  toFun : E → G
  map_one : toFun E'.one = G'.one
  map_mul : ∀ a b, toFun (E'.mul a b) = G'.mul (toFun a) (toFun b)
  map_inv : ∀ a, toFun (E'.inv a) = G'.inv (toFun a)

namespace GroupData
variable {G : Type u} (D : GroupData G)

theorem right_cancel {a b x : G} (h : D.mul a x = D.mul b x) : a = b := by
  have hh := congrArg (fun t => D.mul t (D.inv x)) h
  change D.mul (D.mul a x) (D.inv x) = D.mul (D.mul b x) (D.inv x) at hh
  rw [D.assoc a x, D.assoc b x, D.mul_inv, D.mul_one, D.mul_one] at hh
  exact hh

theorem inv_of_mul_one {a b : G} (h : D.mul a b = D.one) : b = D.inv a := by
  calc
    b = D.mul D.one b := (D.one_mul b).symm
    _ = D.mul (D.mul (D.inv a) a) b := by rw [D.inv_mul a]
    _ = D.mul (D.inv a) (D.mul a b) := D.assoc _ _ _
    _ = D.inv a := by rw [h, D.mul_one]

theorem cancel_middle (a b c : G) :
    D.mul (D.mul a (D.inv b)) (D.mul b c) = D.mul a c := by
  rw [D.assoc a, ← D.assoc (D.inv b) b c, D.inv_mul, D.one_mul]

/-- Cancellation of the shared path lift, as in eq:transport. -/
theorem telescope (p q r x y : G) :
    D.mul (D.mul (D.mul (D.inv p) x) q) (D.mul (D.mul (D.inv q) y) r) =
      D.mul (D.mul (D.inv p) (D.mul x y)) r := by
  calc
    _ = D.mul (D.mul (D.mul (D.mul (D.inv p) x) q) (D.mul (D.inv q) y)) r :=
      (D.assoc _ _ _).symm
    _ = D.mul (D.mul (D.mul (D.inv p) x) (D.mul q (D.mul (D.inv q) y))) r := by
      rw [D.assoc (D.mul (D.inv p) x) q (D.mul (D.inv q) y)]
    _ = D.mul (D.mul (D.mul (D.inv p) x) y) r := by
      rw [← D.assoc q (D.inv q) y, D.mul_inv, D.one_mul]
    _ = _ := by rw [D.assoc (D.inv p) x y]

end GroupData

structure ActionData {G : Type u} (D : GroupData G) (X : Type v) where
  act : G → X → X
  one_act : ∀ b, act D.one b = b
  mul_act : ∀ g h b, act (D.mul g h) b = act g (act h b)

namespace ActionData
variable {G : Type u} {D : GroupData G} {X : Type v} (A : ActionData D X)

theorem inv_act_left (g : G) (b : X) : A.act (D.inv g) (A.act g b) = b := by
  rw [← A.mul_act, D.inv_mul, A.one_act]

theorem inv_act_right (g : G) (b : X) : A.act g (A.act (D.inv g) b) = b := by
  rw [← A.mul_act, D.mul_inv, A.one_act]

end ActionData

-- This is exactly h(g,b)=t_(gb)^(-1) g t_b.
def edge {G : Type u} {X : Type v} (D : GroupData G) (A : ActionData D X)
    (t : X → G) (g : G) (b : X) : G :=
  D.mul (D.mul (D.inv (t (A.act g b))) g) (t b)

theorem edge_cocycle {G : Type u} {X : Type v} (D : GroupData G)
    (A : ActionData D X) (t : X → G) (g h : G) (b : X) :
    edge D A t (D.mul g h) b =
      D.mul (edge D A t g (A.act h b)) (edge D A t h b) := by
  unfold edge
  rw [A.mul_act]
  exact (D.telescope (t (A.act g (A.act h b))) (t (A.act h b)) (t b) g h).symm

theorem edge_one {G : Type u} {X : Type v} (D : GroupData G)
    (A : ActionData D X) (t : X → G) (b : X) :
    edge D A t D.one b = D.one := by
  unfold edge
  rw [A.one_act, D.mul_one, D.inv_mul]

theorem edge_inv {G : Type u} {X : Type v} (D : GroupData G)
    (A : ActionData D X) (t : X → G) (g : G) (b : X) :
    edge D A t (D.inv g) b = D.inv (edge D A t g (A.act (D.inv g) b)) := by
  have h := edge_cocycle D A t g (D.inv g) b
  rw [D.mul_inv, edge_one] at h
  exact D.inv_of_mul_one h.symm

/-- Array data with a base component and an edge for each coset. -/
structure EdgeArray (G : Type u) (E : Type v) (X : Type w) where
  base : G
  edges : X → E

theorem array_ext {G : Type u} {E : Type v} {X : Type w} {a b : EdgeArray G E X}
    (hb : a.base = b.base) (he : ∀ x, a.edges x = b.edges x) : a = b := by
  cases a with
  | mk g v =>
    cases b with
    | mk h w =>
      change g = h at hb
      subst h
      have hv : v = w := funext he
      subst w
      rfl

def arrayMul {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X)
    (v w : EdgeArray G E X) : EdgeArray G E X :=
  ⟨D.mul v.base w.base, fun b => E'.mul (v.edges (A.act w.base b)) (w.edges b)⟩

def arrayOne {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) : EdgeArray G E X :=
  ⟨D.one, fun _ => E'.one⟩

def arrayInv {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X)
    (v : EdgeArray G E X) : EdgeArray G E X :=
  ⟨D.inv v.base, fun b => E'.inv (v.edges (A.act (D.inv v.base) b))⟩

theorem array_mul_assoc {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X)
    (v w z : EdgeArray G E X) :
    arrayMul D E' A (arrayMul D E' A v w) z =
      arrayMul D E' A v (arrayMul D E' A w z) := by
  apply array_ext
  · exact D.assoc _ _ _
  · intro b
    change E'.mul (E'.mul (v.edges (A.act w.base (A.act z.base b)))
        (w.edges (A.act z.base b))) (z.edges b) =
      E'.mul (v.edges (A.act (D.mul w.base z.base) b))
        (E'.mul (w.edges (A.act z.base b)) (z.edges b))
    rw [A.mul_act, E'.assoc]

theorem array_one_mul {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X) (v : EdgeArray G E X) :
    arrayMul D E' A (arrayOne D E') v = v := by
  apply array_ext
  · exact D.one_mul _
  · intro b
    exact E'.one_mul _

theorem array_mul_one {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X) (v : EdgeArray G E X) :
    arrayMul D E' A v (arrayOne D E') = v := by
  apply array_ext
  · exact D.mul_one _
  · intro b
    change E'.mul (v.edges (A.act D.one b)) E'.one = v.edges b
    rw [A.one_act, E'.mul_one]

theorem array_mul_inv {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X) (v : EdgeArray G E X) :
    arrayMul D E' A v (arrayInv D E' A v) = arrayOne D E' := by
  apply array_ext
  · exact D.mul_inv _
  · intro b
    exact E'.mul_inv _

theorem array_inv_mul {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X) (v : EdgeArray G E X) :
    arrayMul D E' A (arrayInv D E' A v) v = arrayOne D E' := by
  apply array_ext
  · exact D.inv_mul _
  · intro b
    change E'.mul (E'.inv (v.edges (A.act (D.inv v.base) (A.act v.base b)))) (v.edges b) = E'.one
    rw [A.inv_act_left, E'.inv_mul]

/-- The array data actually form a group, before restricting edge fibres. -/
def arrayGroup {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X) :
    GroupData (EdgeArray G E X) where
  one := arrayOne D E'
  mul := arrayMul D E' A
  inv := arrayInv D E' A
  assoc := array_mul_assoc D E' A
  one_mul := array_one_mul D E' A
  mul_one := array_mul_one D E' A
  inv_mul := array_inv_mul D E' A
  mul_inv := array_mul_inv D E' A

/-- The legitimate array fibre condition: each edge projects to its
prescribed coset cocycle component. -/
def Valid {G : Type u} {E : Type v} {X : Type w} (D : GroupData G)
    (E' : GroupData E) (A : ActionData D X) (pi : Hom E' D)
    (t : X → G) (v : EdgeArray G E X) : Prop :=
  ∀ b, pi.toFun (v.edges b) = edge D A t v.base b

theorem valid_mul {G : Type u} {E : Type v} {X : Type w} (D : GroupData G)
    (E' : GroupData E) (A : ActionData D X) (pi : Hom E' D)
    (t : X → G) {v w : EdgeArray G E X}
    (hv : Valid D E' A pi t v) (hw : Valid D E' A pi t w) :
    Valid D E' A pi t (arrayMul D E' A v w) := by
  intro b
  change pi.toFun (E'.mul (v.edges (A.act w.base b)) (w.edges b)) =
    edge D A t (D.mul v.base w.base) b
  rw [pi.map_mul, hv, hw, edge_cocycle]

theorem valid_one {G : Type u} {E : Type v} {X : Type w} (D : GroupData G)
    (E' : GroupData E) (A : ActionData D X) (pi : Hom E' D)
    (t : X → G) : Valid D E' A pi t (arrayOne D E') := by
  intro b
  change pi.toFun E'.one = edge D A t D.one b
  rw [pi.map_one, edge_one]

theorem valid_inv {G : Type u} {E : Type v} {X : Type w} (D : GroupData G)
    (E' : GroupData E) (A : ActionData D X) (pi : Hom E' D)
    (t : X → G) {v : EdgeArray G E X}
    (hv : Valid D E' A pi t v) : Valid D E' A pi t (arrayInv D E' A v) := by
  intro b
  change pi.toFun (E'.inv (v.edges (A.act (D.inv v.base) b))) = edge D A t (D.inv v.base) b
  rw [pi.map_inv, hv, edge_inv]

/-- Transport by path lifts p_b. The homomorphism f on the transported
edge groups is supplied. Its actual construction from subgroup laws
(equation eq:fa of the paper) is external. -/
def transportArray {G : Type u} {E : Type v} {L X : Type w}
    (D : GroupData G) (E' : GroupData E) (L' : GroupData L) (A : ActionData D X)
    (p : X → E) (f : Hom E' L') (v : EdgeArray G E X) :
    EdgeArray G L X :=
  ⟨v.base, fun b => f.toFun (E'.mul (E'.mul (E'.inv (p (A.act v.base b))) (v.edges b)) (p b))⟩

theorem transport_mul {G : Type u} {E : Type v} {L X : Type w}
    (D : GroupData G) (E' : GroupData E) (L' : GroupData L) (A : ActionData D X)
    (p : X → E) (f : Hom E' L') (v w : EdgeArray G E X) :
    transportArray D E' L' A p f (arrayMul D E' A v w) =
      arrayMul D L' A (transportArray D E' L' A p f v) (transportArray D E' L' A p f w) := by
  apply array_ext
  · rfl
  · intro b
    change f.toFun (E'.mul (E'.mul (E'.inv (p (A.act (D.mul v.base w.base) b)))
      (E'.mul (v.edges (A.act w.base b)) (w.edges b))) (p b)) =
      L'.mul
        (f.toFun (E'.mul (E'.mul (E'.inv (p (A.act v.base (A.act w.base b))))
          (v.edges (A.act w.base b))) (p (A.act w.base b))))
        (f.toFun (E'.mul (E'.mul (E'.inv (p (A.act w.base b))) (w.edges b)) (p b)))
    rw [A.mul_act, ← f.map_mul, E'.telescope]

/-- Raw path transport, before applying the subgroup homomorphism. -/
def transportEdge {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X)
    (p : X → E) (v : EdgeArray G E X) (b : X) : E :=
  E'.mul (E'.mul (E'.inv (p (A.act v.base b))) (v.edges b)) (p b)

/-- Multiplication telescopes already in the original edge group. -/
theorem transportEdge_mul {G : Type u} {E : Type v} {X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X)
    (p : X → E) (v w : EdgeArray G E X) (b : X) :
    transportEdge D E' A p (arrayMul D E' A v w) b =
      E'.mul (transportEdge D E' A p v (A.act w.base b))
        (transportEdge D E' A p w b) := by
  unfold transportEdge arrayMul
  dsimp
  rw [A.mul_act]
  exact (E'.telescope (p (A.act v.base (A.act w.base b)))
    (p (A.act w.base b)) (p b) (v.edges (A.act w.base b)) (w.edges b)).symm

/-- The locally defined map is represented by an arbitrary total function;
its values outside the admissible subgroup are never used in this lemma.
Only multiplication on admissible inputs is required. -/
def localTransportArray {G : Type u} {E : Type v} {L X : Type w}
    (D : GroupData G) (E' : GroupData E) (A : ActionData D X)
    (p : X → E) (f : E → L) (v : EdgeArray G E X) : EdgeArray G L X :=
  ⟨v.base, fun b => f (transportEdge D E' A p v b)⟩

/-- Local version of equation eq:transport, applicable when f_a is
defined only on the transported subgroup E_H|_{H_a}. The preimages of
two admissible transported edges multiply to the transported product;
hence the latter is admissible, and the subgroup homomorphism's
multiplication law applies. No homomorphism on all of E_H is assumed. -/
theorem transport_mul_local {G : Type u} {E : Type v} {L X : Type w}
    (D : GroupData G) (E' : GroupData E) (L' : GroupData L) (A : ActionData D X)
    (p : X → E) (admissible : E → Prop) (f : E → L)
    (closed : ∀ x y, admissible x → admissible y → admissible (E'.mul x y))
    (mulLaw : ∀ x y, admissible x → admissible y →
      f (E'.mul x y) = L'.mul (f x) (f y))
    (v w : EdgeArray G E X)
    (hv : ∀ b, admissible (transportEdge D E' A p v b))
    (hw : ∀ b, admissible (transportEdge D E' A p w b)) :
    (∀ b, admissible (transportEdge D E' A p (arrayMul D E' A v w) b)) ∧
      localTransportArray D E' A p f (arrayMul D E' A v w) =
        arrayMul D L' A (localTransportArray D E' A p f v)
          (localTransportArray D E' A p f w) := by
  constructor
  · intro b
    rw [transportEdge_mul]
    exact closed _ _ (hv (A.act w.base b)) (hw b)
  · apply array_ext
    · rfl
    · intro b
      change f (transportEdge D E' A p (arrayMul D E' A v w) b) =
        L'.mul (f (transportEdge D E' A p v (A.act w.base b)))
          (f (transportEdge D E' A p w b))
      rw [transportEdge_mul]
      exact mulLaw _ _ (hv (A.act w.base b)) (hw b)

/-! The finite-cycle gauge criterion used for the comparison of coarse
fibres. We prove both implications, with all intermediate conjugators
in the kernel of the projection. -/

def loopProduct {E : Type u} (D : GroupData E) : List E → E
  | [] => D.one
  | v :: vs => D.mul (loopProduct D vs) v

inductive SameEdges {E : Type u} {G : Type v} {D : GroupData E} {B : GroupData G}
    (pi : Hom D B) : List E → List E → Prop where
  | nil : SameEdges pi [] []
  | cons {v w : E} {vs ws : List E} :
      pi.toFun v = pi.toFun w → SameEdges pi vs ws →
      SameEdges pi (v :: vs) (w :: ws)

/-- A chain of edge conjugators from start to finish, each in the kernel.
The edge equation is w_i=c_(i+1) v_i c_i^(-1). -/
inductive GaugePath {E : Type u} {G : Type v} {D : GroupData E} {B : GroupData G}
    (pi : Hom D B) : List E → List E → E → E → Prop where
  | nil (c : E) : pi.toFun c = B.one → GaugePath pi [] [] c c
  | cons {v w : E} {vs ws : List E} {c next finish : E}
      (hc : pi.toFun c = B.one)
      (hedge : w = D.mul (D.mul next v) (D.inv c))
      (tail : GaugePath pi vs ws next finish) :
      GaugePath pi (v :: vs) (w :: ws) c finish

def nextGauge {E : Type u} (D : GroupData E) (v w c : E) : E :=
  D.mul (D.mul w c) (D.inv v)

theorem next_gauge_edge {E : Type u} (D : GroupData E) (v w c : E) :
    w = D.mul (D.mul (nextGauge D v w c) v) (D.inv c) := by
  unfold nextGauge
  rw [D.assoc (D.mul w c) (D.inv v) v, D.inv_mul, D.mul_one,
    D.assoc w c (D.inv c), D.mul_inv, D.mul_one]

theorem next_gauge_kernel {E : Type u} {G : Type v} {D : GroupData E} {B : GroupData G}
    (pi : Hom D B) (v w c : E) (hv : pi.toFun v = pi.toFun w)
    (hc : pi.toFun c = B.one) : pi.toFun (nextGauge D v w c) = B.one := by
  unfold nextGauge
  rw [pi.map_mul, pi.map_mul, pi.map_inv, hc, B.mul_one, hv, B.mul_inv]

/-- Existence of the path of kernel gauges from ANY prescribed starting
gauge, with no endpoint compatibility assumed. -/
theorem gauge_path_exists {E : Type u} {G : Type v} {D : GroupData E} {B : GroupData G}
    (pi : Hom D B) {vs ws : List E} (h : SameEdges pi vs ws)
    (c : E) (hc : pi.toFun c = B.one) :
    ∃ finish, GaugePath pi vs ws c finish := by
  induction h generalizing c with
  | nil => exact ⟨c, GaugePath.nil c hc⟩
  | @cons v w vs ws he ht ih =>
    obtain ⟨finish, hfinish⟩ := ih (nextGauge D v w c) (next_gauge_kernel pi v w c he hc)
    exact ⟨finish, GaugePath.cons hc (next_gauge_edge D v w c) hfinish⟩

theorem gauge_start_kernel {E : Type u} {G : Type v} {D : GroupData E} {B : GroupData G}
    {pi : Hom D B} {vs ws : List E} {c finish : E} (h : GaugePath pi vs ws c finish) :
    pi.toFun c = B.one := by
  cases h with
  | nil c hc => exact hc
  | cons hc he ht => exact hc

/-- The loop product transforms by the two endpoint gauges. -/
theorem gauge_loop_product {E : Type u} {G : Type v} {D : GroupData E} {B : GroupData G}
    {pi : Hom D B} {vs ws : List E} {c finish : E} (h : GaugePath pi vs ws c finish) :
    loopProduct D ws = D.mul (D.mul finish (loopProduct D vs)) (D.inv c) := by
  induction h with
  | nil c hc =>
    change D.one = D.mul (D.mul c D.one) (D.inv c)
    rw [D.mul_one, D.mul_inv]
  | @cons v w vs ws c next finish hc he ht ih =>
    change D.mul (loopProduct D ws) w =
      D.mul (D.mul finish (D.mul (loopProduct D vs) v)) (D.inv c)
    rw [ih, he]
    calc
      _ = D.mul (D.mul (D.mul (D.mul finish (loopProduct D vs)) (D.inv next))
          (D.mul next v)) (D.inv c) := (D.assoc _ _ _).symm
      _ = D.mul (D.mul (D.mul finish (loopProduct D vs)) v) (D.inv c) := by
        rw [D.cancel_middle]
      _ = _ := by rw [D.assoc finish (loopProduct D vs) v]

/-- Cycle orbit identification: the loop products are conjugate by a
kernel element iff a path of kernel gauges closes on the same element.
This is the finite-cycle argument of Sections 3--4. -/
theorem cycle_gauge_iff {E : Type u} {G : Type v} {D : GroupData E} {B : GroupData G}
    (pi : Hom D B) {vs ws : List E} (hedges : SameEdges pi vs ws) :
    (∃ c, pi.toFun c = B.one ∧
      loopProduct D ws = D.mul (D.mul c (loopProduct D vs)) (D.inv c)) ↔
      ∃ c, GaugePath pi vs ws c c := by
  constructor
  · rintro ⟨c, hc, hlo⟩
    obtain ⟨finish, hpath⟩ := gauge_path_exists pi hedges c hc
    have he := (gauge_loop_product hpath).symm.trans hlo
    have h1 := D.right_cancel he
    have h2 := D.right_cancel h1
    subst finish
    exact ⟨c, hpath⟩
  · rintro ⟨c, hpath⟩
    exact ⟨c, gauge_start_kernel hpath, gauge_loop_product hpath⟩

#print axioms GroupData.telescope
#print axioms edge_cocycle
#print axioms edge_inv
#print axioms arrayGroup
#print axioms valid_mul
#print axioms valid_inv
#print axioms transport_mul
#print axioms transportEdge_mul
#print axioms transport_mul_local
#print axioms gauge_path_exists
#print axioms gauge_loop_product
#print axioms cycle_gauge_iff
end CoarseTransfer
